import gc
import json
import math
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from pathlib import Path


def _resolve_dir(env_name, default):
    raw = (os.environ.get(env_name) or "").strip()
    path = Path(raw).expanduser() if raw else default
    if not path.is_absolute():
        path = (BASE_DIR / path).resolve()
    return path


BASE_DIR = Path(__file__).resolve().parent
VOICES_DIR = _resolve_dir("VOICECLONE_VOICES_DIR", BASE_DIR / "models" / "voices")
XTTS_DIR = _resolve_dir("VOICECLONE_XTTS_DIR", BASE_DIR / "models" / "voiceclone" / "xtts_v2")
XTTS_BACKEND = BASE_DIR / "clone_xtts_backend.py"

ENGINE = "xtts+piper"
XTTS_MODEL_NAME = "xtts_v2"
DEFAULT_RATE = 1.0
MIN_RATE = 0.5
MAX_RATE = 1.5
DEFAULT_VOLUME = 1.0
MIN_VOLUME = 0.0
MAX_VOLUME = 2.0
DEFAULT_IDLE_UNLOAD_SEC = 600.0
MAX_TEXT_CHARS = 500
PEAK_LIMIT = 0.97
MIN_REF_SEC = 3.0
MAX_REF_SEC = 30.0
PIPER_SENTENCE_SILENCE = 0.12
MAX_PIPER_CACHE = 4
REQUIRED_XTTS_FILES = (
    "config.json",
    "model.pth",
    "vocab.json",
    "speakers_xtts.pth",
    "dvae.pth",
    "mel_stats.pth",
)

_CREATE_NO_WINDOW = 0x08000000 if os.name == "nt" else 0
_CYRILLIC_RE = re.compile(r"[А-Яа-яЁё]")
_EMOJI_RE = re.compile(
    "["
    "\U0001F000-\U0001FAFF"
    "\U00002600-\U000027BF"
    "\U00002B00-\U00002BFF"
    "\U00002300-\U000023FF"
    "\U0001F1E6-\U0001F1FF"
    "\uFE0E\uFE0F\u200D\u20E3"
    "]+"
)
_MD_LINK_RE = re.compile(r"!?\[([^\]]*)\]\([^)]*\)")

_UNITS_M = ["ноль", "один", "два", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять"]
_UNITS_F = ["ноль", "одна", "две", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять"]
_TEENS = [
    "десять",
    "одиннадцать",
    "двенадцать",
    "тринадцать",
    "четырнадцать",
    "пятнадцать",
    "шестнадцать",
    "семнадцать",
    "восемнадцать",
    "девятнадцать",
]
_TENS = ["", "", "двадцать", "тридцать", "сорок", "пятьдесят", "шестьдесят", "семьдесят", "восемьдесят", "девяносто"]
_HUNDREDS = ["", "сто", "двести", "триста", "четыреста", "пятьсот", "шестьсот", "семьсот", "восемьсот", "девятьсот"]

_xtts_proc = None
_xtts_loaded = False
_piper_voices = {}
_runtime_dir = None
_xtts_seq = 0
_play_device_logged = False
_output_device = None
_default_voice = ""
_default_rate = DEFAULT_RATE
_default_volume = DEFAULT_VOLUME


def log(message):
    try:
        print(f"[clone_tts_worker {time.strftime('%H:%M:%S')}] {message}", file=sys.stderr, flush=True)
    except Exception:
        pass


def _init_stdio():
    for stream in (sys.stdin, sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass
    real_stdout = sys.stdout
    protocol = real_stdout
    try:
        real_stdout.flush()
        proto_fd = os.dup(real_stdout.fileno())
        os.dup2(sys.stderr.fileno(), real_stdout.fileno())
        protocol = os.fdopen(proto_fd, "w", encoding="utf-8", newline="\n")
    except Exception as exc:
        log(f"stdio redirection failed: {exc}")
    sys.stdout = sys.stderr
    return protocol


def _send(protocol, obj):
    try:
        protocol.write(json.dumps(obj, ensure_ascii=False) + "\n")
        protocol.flush()
    except Exception as exc:
        log(f"stdout write failed: {exc}")


def _stdin_is_pipe():
    if os.name != "nt":
        try:
            import stat

            return stat.S_ISFIFO(os.fstat(0).st_mode)
        except Exception:
            return False
    try:
        import ctypes
        import msvcrt
        from ctypes import wintypes

        handle = msvcrt.get_osfhandle(sys.stdin.fileno())
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        get_file_type = kernel32.GetFileType
        get_file_type.argtypes = [wintypes.HANDLE]
        get_file_type.restype = wintypes.DWORD
        return get_file_type(handle) == 3
    except Exception:
        return False


def _reader_windows_pipe(target_queue):
    import ctypes
    import msvcrt
    from ctypes import wintypes

    fd = sys.stdin.fileno()
    handle = msvcrt.get_osfhandle(fd)
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    if not _stdin_is_pipe():
        return False
    peek = kernel32.PeekNamedPipe
    peek.argtypes = [
        wintypes.HANDLE,
        wintypes.LPVOID,
        wintypes.DWORD,
        wintypes.LPDWORD,
        wintypes.LPDWORD,
        wintypes.LPDWORD,
    ]
    peek.restype = wintypes.BOOL
    buf = b""
    while True:
        available = wintypes.DWORD(0)
        if not peek(handle, None, 0, None, ctypes.byref(available), None):
            break
        if available.value:
            try:
                chunk = os.read(fd, min(int(available.value), 65536))
            except OSError:
                break
            if not chunk:
                break
            buf += chunk
            while True:
                idx = buf.find(b"\n")
                if idx < 0:
                    break
                line = buf[:idx].rstrip(b"\r")
                buf = buf[idx + 1 :]
                target_queue.put(("line", line.decode("utf-8", "replace")))
        else:
            time.sleep(0.02)
    if buf.strip():
        target_queue.put(("line", buf.decode("utf-8", "replace")))
    return True


def _stdin_reader(target_queue):
    try:
        if os.name == "nt" and _reader_windows_pipe(target_queue):
            return
        for line in sys.stdin:
            target_queue.put(("line", line))
    except Exception as exc:
        log(f"stdin reader failed: {exc}")
    finally:
        target_queue.put(("eof", None))


def _preload_imports():
    try:
        t0 = time.perf_counter()
        import numpy  # noqa: F401
        import soundfile  # noqa: F401

        log(f"libraries preloaded in {time.perf_counter() - t0:.2f}s")
    except Exception as exc:
        log(f"library preload failed: {exc}")


def _read_idle_sec():
    raw = os.environ.get("TTS_IDLE_UNLOAD_SEC")
    if raw is None or not str(raw).strip():
        return DEFAULT_IDLE_UNLOAD_SEC
    try:
        value = float(str(raw).strip().replace(",", "."))
    except ValueError:
        log(f"invalid TTS_IDLE_UNLOAD_SEC={raw!r}, using {DEFAULT_IDLE_UNLOAD_SEC:g}")
        return DEFAULT_IDLE_UNLOAD_SEC
    return max(0.0, value)


def _parse_rate(raw, default=DEFAULT_RATE):
    if raw is None or (isinstance(raw, str) and not raw.strip()):
        return default
    try:
        value = float(str(raw).strip().replace(",", "."))
    except Exception:
        return default
    if not math.isfinite(value):
        return default
    return min(MAX_RATE, max(MIN_RATE, value))


def _parse_volume(raw, default=DEFAULT_VOLUME):
    if raw is None or (isinstance(raw, str) and not raw.strip()):
        return default
    try:
        value = float(str(raw).strip().replace(",", "."))
    except Exception:
        return default
    if not math.isfinite(value):
        return default
    return min(MAX_VOLUME, max(MIN_VOLUME, value))


def _rss_mb():
    try:
        import psutil

        return round(psutil.Process().memory_info().rss / (1024 * 1024), 1)
    except Exception:
        return None


def _find_reference(folder):
    direct = folder / "reference.wav"
    if direct.is_file():
        return direct
    try:
        for child in folder.iterdir():
            if child.is_file() and child.name.lower() == "reference.wav":
                return child
    except OSError:
        pass
    return None


def _scan_voices():
    records = {}
    if not VOICES_DIR.is_dir():
        return records
    try:
        entries = sorted(VOICES_DIR.iterdir(), key=lambda p: p.name.lower())
    except OSError as exc:
        log(f"voices dir scan failed: {exc}")
        return records
    folder_voices = set()
    for child in entries:
        if child.is_dir() and child.name.strip():
            ref = _find_reference(child)
            if ref is not None:
                canonical = f"clone:{child.name}"
                records[canonical.lower()] = {
                    "canonical": canonical,
                    "engine": "xtts",
                    "name": child.name,
                    "ref": ref,
                }
                folder_voices.add(child.name.lower())
    for child in entries:
        if not child.is_file():
            continue
        name = child.name
        lower = name.lower()
        if lower.endswith(".wav"):
            stem = name[:-4]
            if not stem or stem.lower() == "reference":
                continue
            if stem.lower() in folder_voices:
                continue
            canonical = f"clone:{stem}"
            key = canonical.lower()
            if key not in records:
                records[key] = {
                    "canonical": canonical,
                    "engine": "xtts",
                    "name": stem,
                    "ref": child,
                }
        elif lower.endswith(".onnx"):
            stem = name[:-5]
            if not stem:
                continue
            config = child.with_name(name + ".json")
            if not config.is_file():
                wanted = (name + ".json").lower()
                config = None
                try:
                    for sibling in child.parent.iterdir():
                        if sibling.is_file() and sibling.name.lower() == wanted:
                            config = sibling
                            break
                except OSError:
                    config = None
            if config is None or not config.is_file():
                log(f"piper voice {name} skipped: config {name}.json not found")
                continue
            canonical = f"piper:{stem}"
            records[canonical.lower()] = {
                "canonical": canonical,
                "engine": "piper",
                "name": stem,
                "onnx": child,
                "config": config,
            }
    return records


def _voice_list(records=None):
    recs = records if records is not None else _scan_voices()
    return [rec["canonical"] for rec in sorted(recs.values(), key=lambda r: r["canonical"].lower())]


def _resolve_voice(requested, records=None):
    recs = records if records is not None else _scan_voices()
    key = str(requested or "").strip().lower()
    if not key:
        return None, "voice is empty"
    if key in recs:
        return recs[key], None
    matches = [rec for rec in recs.values() if rec["name"].lower() == key]
    if len(matches) == 1:
        return matches[0], None
    if len(matches) > 1:
        options = ", ".join(sorted(rec["canonical"] for rec in matches))
        return None, f"voice {requested!r} is ambiguous; use one of: {options}"
    available = ", ".join(_voice_list(recs)) or "(none)"
    return None, f"unknown voice {requested!r}; available: {available}"


def _pick_default_voice(records=None, warn=False):
    recs = records if records is not None else _scan_voices()
    raw = (os.environ.get("TTS_VOICE") or "").strip()
    if raw:
        rec, err = _resolve_voice(raw, recs)
        if rec is not None:
            return rec["canonical"]
        if warn:
            log(f"TTS_VOICE={raw!r} not available ({err}); using auto default")
    ordered = sorted(recs.values(), key=lambda r: r["canonical"].lower())
    for engine in ("xtts", "piper"):
        for rec in ordered:
            if rec["engine"] == engine:
                return rec["canonical"]
    return ""


def _xtts_model_present():
    return all((XTTS_DIR / name).is_file() for name in REQUIRED_XTTS_FILES)


def _xtts_alive():
    return _xtts_proc is not None and _xtts_proc.poll() is None


def _any_loaded():
    return (_xtts_loaded and _xtts_alive()) or bool(_piper_voices)


def _start_xtts_child():
    global _xtts_proc, _xtts_loaded
    if _xtts_alive():
        return _xtts_proc
    if not XTTS_BACKEND.is_file():
        raise FileNotFoundError(f"XTTS backend script not found: {XTTS_BACKEND}")
    env = os.environ.copy()
    env.setdefault("HF_HUB_OFFLINE", "1")
    env.setdefault("TRANSFORMERS_OFFLINE", "1")
    env.setdefault("TOKENIZERS_PARALLELISM", "false")
    env["PYTHONIOENCODING"] = "utf-8"
    env["VOICECLONE_XTTS_DIR"] = str(XTTS_DIR)
    log(f"starting XTTS backend: {sys.executable} {XTTS_BACKEND.name}")
    proc = subprocess.Popen(
        [sys.executable, "-u", str(XTTS_BACKEND)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=None,
        text=True,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
        cwd=str(BASE_DIR),
        env=env,
        creationflags=_CREATE_NO_WINDOW,
    )
    _xtts_proc = proc
    _xtts_loaded = False
    return proc


def _stop_xtts(reason=""):
    global _xtts_proc, _xtts_loaded
    proc = _xtts_proc
    was_loaded = _xtts_loaded
    _xtts_proc = None
    _xtts_loaded = False
    if proc is None:
        return False
    alive = proc.poll() is None
    if alive:
        try:
            if proc.stdin is not None and not proc.stdin.closed:
                proc.stdin.write(json.dumps({"cmd": "quit"}) + "\n")
                proc.stdin.flush()
        except Exception:
            pass
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            try:
                proc.terminate()
                proc.wait(timeout=3)
            except Exception:
                try:
                    proc.kill()
                    proc.wait(timeout=2)
                except Exception:
                    pass
    for stream in (proc.stdin, proc.stdout):
        try:
            if stream is not None:
                stream.close()
        except Exception:
            pass
    log(f"XTTS backend stopped ({reason}); was_loaded={was_loaded}, was_alive={alive}")
    return was_loaded or alive


def _child_request(payload):
    global _xtts_loaded
    proc = _start_xtts_child()
    try:
        proc.stdin.write(json.dumps(payload, ensure_ascii=False) + "\n")
        proc.stdin.flush()
        line = proc.stdout.readline()
    except Exception as exc:
        _stop_xtts("backend I/O error")
        raise RuntimeError(f"XTTS backend I/O failed: {exc}") from exc
    if not line:
        rc = proc.poll()
        _stop_xtts("backend exited")
        raise RuntimeError(f"XTTS backend exited unexpectedly (code {rc})")
    try:
        resp = json.loads(line)
    except Exception as exc:
        _stop_xtts("backend protocol error")
        raise RuntimeError(f"XTTS backend returned invalid json: {exc}") from exc
    if not isinstance(resp, dict):
        _stop_xtts("backend protocol error")
        raise RuntimeError("XTTS backend returned non-object response")
    return resp


def _ensure_xtts_loaded():
    global _xtts_loaded
    if _xtts_loaded and _xtts_alive():
        return
    resp = _child_request({"cmd": "load"})
    if not resp.get("ok"):
        error = resp.get("error") or "XTTS model load failed"
        _stop_xtts("load failed")
        raise RuntimeError(error)
    _xtts_loaded = True


def _clear_piper(reason=""):
    if not _piper_voices:
        return False
    _piper_voices.clear()
    gc.collect()
    log(f"piper voices unloaded ({reason})")
    return True


def _unload_all(reason=""):
    did_xtts = _stop_xtts(reason)
    did_piper = _clear_piper(reason)
    return bool(did_xtts or did_piper)


def _ensure_piper_voice(rec):
    onnx = rec["onnx"]
    config = rec["config"]
    key = str(onnx.resolve()).lower()
    try:
        stat = onnx.stat()
        cstat = config.stat()
        version = (stat.st_mtime_ns, stat.st_size, cstat.st_mtime_ns, cstat.st_size)
    except OSError as exc:
        raise FileNotFoundError(f"piper voice files not accessible: {exc}") from exc
    cached = _piper_voices.get(key)
    if cached is not None and cached["version"] == version:
        return cached["voice"]
    if _xtts_alive() or _xtts_loaded:
        _stop_xtts("switching to piper")
    if len(_piper_voices) >= MAX_PIPER_CACHE and key not in _piper_voices:
        _piper_voices.pop(next(iter(_piper_voices)))
    from piper_tts import PiperVoice

    t0 = time.perf_counter()
    log(f"loading piper voice {rec['canonical']} from {onnx}")
    voice = PiperVoice.load(str(onnx), config_path=str(config))
    load_sec = time.perf_counter() - t0
    _piper_voices[key] = {
        "voice": voice,
        "version": version,
        "canonical": rec["canonical"],
        "load_sec": load_sec,
    }
    log(f"piper voice {rec['canonical']} loaded in {load_sec:.2f}s, rss={_rss_mb()}MB")
    return voice


def _synthesize_piper(rec, text, rate):
    import numpy as np
    from piper_tts import SynthesisConfig

    voice = _ensure_piper_voice(rec)
    t0 = time.perf_counter()
    chunks = list(
        voice.synthesize(
            text,
            SynthesisConfig(length_scale=1.0 / rate, sentence_silence=PIPER_SENTENCE_SILENCE),
        )
    )
    synth = time.perf_counter() - t0
    arrays = []
    sample_rate = 0
    for chunk in chunks:
        arr = np.asarray(chunk.audio_float_array, dtype=np.float32).reshape(-1)
        if arr.size:
            arrays.append(arr)
            sample_rate = int(chunk.sample_rate)
    if not arrays:
        raise RuntimeError("piper returned no audio")
    return np.concatenate(arrays), sample_rate, synth


def _check_reference(ref):
    import numpy as np
    import soundfile as sf

    path = Path(ref)
    if not path.is_file():
        raise FileNotFoundError(f"reference wav not found: {path}")
    try:
        info = sf.info(str(path))
    except Exception as exc:
        raise ValueError(f"reference wav is not readable: {path} ({exc})") from exc
    if info.samplerate <= 0 or info.frames <= 0:
        raise ValueError(f"reference wav is empty: {path}")
    duration = info.frames / float(info.samplerate)
    if duration < MIN_REF_SEC:
        raise ValueError(
            f"reference wav is too short: {duration:.1f}s (need at least {MIN_REF_SEC:g}s, recommended 6-30s)"
        )
    frames = min(int(info.frames), int(info.samplerate * MAX_REF_SEC))
    try:
        data, _ = sf.read(str(path), frames=frames, dtype="float32", always_2d=True)
    except Exception as exc:
        raise ValueError(f"reference wav read failed: {path} ({exc})") from exc
    if data.size == 0 or float(np.max(np.abs(data))) < 1e-4:
        raise ValueError(f"reference wav is silent: {path}")
    if duration > MAX_REF_SEC:
        log(f"reference {path.name} is {duration:.1f}s; XTTS uses the first {MAX_REF_SEC:g}s")
    return duration


def _new_xtts_temp():
    global _runtime_dir, _xtts_seq
    if _runtime_dir is None or not _runtime_dir.is_dir():
        _runtime_dir = Path(tempfile.mkdtemp(prefix="clone-tts-"))
        log(f"runtime temp dir: {_runtime_dir}")
    _xtts_seq += 1
    return _runtime_dir / f"xtts_{os.getpid()}_{_xtts_seq}.wav"


def _cleanup_runtime_dir():
    global _runtime_dir
    if _runtime_dir is not None:
        shutil.rmtree(_runtime_dir, ignore_errors=True)
        _runtime_dir = None


def _maybe_save(req, samples, sample_rate):
    raw = req.get("save")
    if not isinstance(raw, str) or not raw.strip():
        raw = req.get("out")
    if not isinstance(raw, str) or not raw.strip():
        return None
    try:
        import soundfile as sf

        path = Path(raw.strip().strip('"'))
        if not path.is_absolute():
            path = (BASE_DIR / path).resolve()
        path.parent.mkdir(parents=True, exist_ok=True)
        sf.write(str(path), samples, sample_rate, subtype="PCM_16")
        return str(path)
    except Exception as exc:
        log(f"optional save failed: {exc}")
        return None


def _parse_output_device(raw):
    if raw is None or isinstance(raw, bool):
        return None
    if isinstance(raw, int):
        return raw if raw >= 0 else None
    if isinstance(raw, float) and raw.is_integer():
        return int(raw) if raw >= 0 else None
    text = str(raw).strip()
    if not text:
        return None
    try:
        return int(text)
    except ValueError:
        return text


def _play_audio(samples, sample_rate, device=None):
    global _play_device_logged
    import numpy as np
    import sounddevice as sd

    if device is None:
        device = _output_device
    if not _play_device_logged:
        _play_device_logged = True
        try:
            info = sd.query_devices(device if device is not None else sd.default.device[1], "output")
            log(f"output device: {info.get('name')} (default samplerate {info.get('default_samplerate')})")
        except Exception as exc:
            log(f"output device lookup failed: {exc}")
    try:
        sd.stop()
    except Exception:
        pass
    attempts = [device] if device is not None else []
    attempts.append(None)
    last_error = None
    for dev in attempts:
        try:
            sd.play(samples, sample_rate, device=dev, blocking=True)
            return
        except Exception as exc:
            last_error = exc
            where = f"device {dev!r}" if dev is not None else "default output"
            log(f"playback at {sample_rate} Hz on {where} failed: {exc}")
    try:
        info = sd.query_devices(device if device is not None else sd.default.device[1], "output")
    except Exception:
        try:
            info = sd.query_devices(kind="output")
        except Exception:
            info = None
    target = int(round(float((info or {}).get("default_samplerate") or 0)))
    if target <= 0 or target == sample_rate or samples.size == 0:
        raise RuntimeError(f"audio playback failed: {last_error}") from last_error
    n_out = max(1, int(round(samples.size * target / float(sample_rate))))
    x_old = np.linspace(0.0, 1.0, num=samples.size, endpoint=False)
    x_new = np.linspace(0.0, 1.0, num=n_out, endpoint=False)
    resampled = np.interp(x_new, x_old, samples).astype(np.float32)
    last_error = None
    for dev in attempts:
        try:
            sd.play(resampled, target, device=dev, blocking=True)
            return
        except Exception as exc:
            last_error = exc
            where = f"device {dev!r}" if dev is not None else "default output"
            log(f"resampled playback at {target} Hz on {where} failed: {exc}")
    raise RuntimeError(f"audio playback failed: {last_error}") from last_error


def _triple_words(n, feminine=False):
    words = []
    hundreds, rest = divmod(n, 100)
    if hundreds:
        words.append(_HUNDREDS[hundreds])
    if rest >= 20:
        tens, units = divmod(rest, 10)
        words.append(_TENS[tens])
        if units:
            words.append((_UNITS_F if feminine else _UNITS_M)[units])
    elif rest >= 10:
        words.append(_TEENS[rest - 10])
    elif rest > 0:
        words.append((_UNITS_F if feminine else _UNITS_M)[rest])
    return words


def _plural(n, forms):
    n = abs(int(n)) % 100
    if 11 <= n <= 19:
        return forms[2]
    n %= 10
    if n == 1:
        return forms[0]
    if 2 <= n <= 4:
        return forms[1]
    return forms[2]


def _int_to_words_ru(value):
    value = int(value)
    if value < 0:
        return "минус " + _int_to_words_ru(-value)
    if value == 0:
        return "ноль"
    if value >= 1_000_000_000:
        return " ".join(_UNITS_M[int(ch)] for ch in str(value))
    parts = []
    millions, rest = divmod(value, 1_000_000)
    thousands, units = divmod(rest, 1000)
    if millions:
        parts.extend(_triple_words(millions))
        parts.append(_plural(millions, ("миллион", "миллиона", "миллионов")))
    if thousands:
        parts.extend(_triple_words(thousands, feminine=True))
        parts.append(_plural(thousands, ("тысяча", "тысячи", "тысяч")))
    if units:
        parts.extend(_triple_words(units))
    return " ".join(parts)


def _replace_numbers(text):
    if not any(ch.isdigit() for ch in text):
        return text
    text = re.sub(r"(\d)[.,](\d)", r"\1 запятая \2", text)

    def repl(match):
        run = match.group(0)
        try:
            if len(run) > 9:
                return " ".join(_UNITS_M[int(ch)] for ch in run)
            return _int_to_words_ru(int(run))
        except Exception:
            return run

    return re.sub(r"\d+", repl, text)


def _clean_text(text):
    text = str(text or "")
    text = re.sub(r"```[a-zA-Z0-9_+.-]*", " ", text)
    text = text.replace("`", " ")
    text = _MD_LINK_RE.sub(r"\1", text)
    text = re.sub(r"(?m)^\s{0,3}(?:#{1,6}|>+|[-*+•])\s+", "", text)
    text = text.replace("**", "").replace("__", "").replace("~~", "")
    text = re.sub(r"[*_]", " ", text)
    text = _EMOJI_RE.sub("", text)
    text = re.sub(r"[«»„“”‟]", "", text)
    text = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", " ", text)
    text = re.sub(r"\s+", " ", text).strip()
    text = _replace_numbers(text)
    text = re.sub(r"\s+([.,!?;:…])", r"\1", text)
    text = re.sub(r"\s+", " ", text).strip()
    if len(text) > MAX_TEXT_CHARS:
        cut = text[:MAX_TEXT_CHARS]
        idx = -1
        for sep in (". ", "! ", "? ", ", ", " "):
            idx = max(idx, cut.rfind(sep))
        if idx > MAX_TEXT_CHARS // 2:
            cut = cut[:idx]
        text = cut.rstrip(" ,;:-–—")
    return text.strip()


def _handle_say(req):
    import numpy as np
    import soundfile as sf

    t0 = time.perf_counter()
    text_raw = req.get("text")
    if not isinstance(text_raw, str) or not text_raw.strip():
        return {"ok": False, "error": "text is empty or not a string"}
    voice_raw = req.get("voice")
    if voice_raw is None or (isinstance(voice_raw, str) and not voice_raw.strip()):
        use_default = True
        requested = None
    elif isinstance(voice_raw, str):
        use_default = False
        requested = voice_raw.strip()
    else:
        return {"ok": False, "error": "voice must be a string"}
    rate = _parse_rate(req.get("rate"), _default_rate)
    volume = _parse_volume(req.get("volume"), _default_volume)
    out_device = _parse_output_device(req.get("output_device")) if "output_device" in req else None
    text = _clean_text(text_raw)
    if not text:
        return {"ok": False, "error": "text is empty after cleaning"}
    if not _CYRILLIC_RE.search(text):
        return {
            "ok": False,
            "error": "no speakable text: only Russian (Cyrillic) is supported; "
            "pass Russian pronunciation (e.g. 'Дедлок')",
        }
    records = _scan_voices()
    if use_default:
        default_name = _pick_default_voice(records)
        if not default_name:
            return {
                "ok": False,
                "error": "no voices available: add models\\voices\\<name>\\reference.wav (clone) "
                "or models\\voices\\<name>.onnx + <name>.onnx.json (piper)",
            }
        rec, err = _resolve_voice(default_name, records)
    else:
        rec, err = _resolve_voice(requested, records)
    if rec is None:
        return {"ok": False, "error": err or "unknown voice"}
    canonical = rec["canonical"]
    engine = rec["engine"]
    child_resp = None
    if engine == "xtts":
        if _piper_voices:
            _clear_piper("switching to XTTS")
        try:
            _check_reference(rec["ref"])
        except Exception as exc:
            return {"ok": False, "error": f"reference wav error for {canonical}: {exc}"}
        try:
            _ensure_xtts_loaded()
        except Exception as exc:
            log("XTTS load failed:\n" + traceback.format_exc())
            return {"ok": False, "error": f"XTTS model load failed: {exc}"}
        temp_wav = _new_xtts_temp()
        try:
            child_resp = _child_request(
                {"cmd": "say", "text": text, "ref": str(rec["ref"]), "rate": rate, "out": str(temp_wav)}
            )
            if not child_resp.get("ok"):
                return {
                    "ok": False,
                    "error": child_resp.get("error") or "XTTS synthesis failed",
                    "text": text,
                    "voice": canonical,
                }
            data, sr = sf.read(str(temp_wav), dtype="float32", always_2d=False)
            samples = np.asarray(data, dtype=np.float32).reshape(-1)
        except Exception as exc:
            log("XTTS synthesis failed:\n" + traceback.format_exc())
            return {"ok": False, "error": f"XTTS synthesis failed: {exc}", "text": text, "voice": canonical}
        finally:
            try:
                temp_wav.unlink(missing_ok=True)
            except OSError:
                pass
        synth = float(child_resp.get("synth", 0.0))
        sr = int(sr)
    else:
        try:
            samples, sr, synth = _synthesize_piper(rec, text, rate)
        except Exception as exc:
            log("piper synthesis failed:\n" + traceback.format_exc())
            return {"ok": False, "error": f"piper synthesis failed: {exc}", "text": text, "voice": canonical}
    if samples.size == 0:
        return {"ok": False, "error": "synthesis returned no audio", "text": text, "voice": canonical}
    peak = float(np.max(np.abs(samples)))
    if peak > PEAK_LIMIT:
        samples = (samples * (0.95 / peak)).astype(np.float32)
    if volume != 1.0:
        samples = np.clip(samples * volume, -1.0, 1.0).astype(np.float32)
    duration = samples.size / float(sr)
    saved = _maybe_save(req, samples, sr)
    t_play = time.perf_counter()
    try:
        _play_audio(samples, sr, device=out_device)
    except Exception as exc:
        log("playback failed:\n" + traceback.format_exc())
        resp = {
            "ok": False,
            "error": f"playback failed: {exc}",
            "text": text,
            "voice": canonical,
            "synth": round(synth, 3),
            "duration": round(duration, 3),
            "engine": engine,
        }
        if saved:
            resp["saved"] = saved
        return resp
    play = time.perf_counter() - t_play
    elapsed = time.perf_counter() - t0
    log(
        f"say engine={engine} voice={canonical} rate={rate:g} volume={volume:g} chars={len(text)} "
        f"synth={synth:.3f}s play={play:.3f}s dur={duration:.2f}s total={elapsed:.3f}s text={text!r}"
    )
    resp = {
        "ok": True,
        "text": text,
        "voice": canonical,
        "elapsed": round(elapsed, 3),
        "duration": round(duration, 3),
        "synth": round(synth, 3),
        "rate": rate,
        "volume": volume,
        "engine": engine,
        "play": round(play, 3),
        "sample_rate": int(sr),
    }
    if saved:
        resp["saved"] = saved
    if engine == "xtts" and child_resp is not None:
        if child_resp.get("rss_mb") is not None:
            resp["rss_mb"] = child_resp.get("rss_mb")
        if child_resp.get("loaded_now"):
            resp["loaded_now"] = True
    else:
        rss = _rss_mb()
        if rss is not None:
            resp["rss_mb"] = rss
    return resp


def _ping_payload():
    records = _scan_voices()
    voice = _pick_default_voice(records)
    xtts_loaded = bool(_xtts_loaded and _xtts_alive())
    piper_loaded = bool(_piper_voices)
    ordered = sorted(records.values(), key=lambda r: r["canonical"].lower())
    return {
        "ok": True,
        "loaded": bool(xtts_loaded or piper_loaded),
        "voice": voice,
        "voices": [rec["canonical"] for rec in ordered],
        "engine": ENGINE,
        "model": XTTS_MODEL_NAME,
        "device": "cpu",
        "rate": _default_rate,
        "engines": {
            "xtts": {
                "loaded": xtts_loaded,
                "model_dir": str(XTTS_DIR),
                "model_present": _xtts_model_present(),
            },
            "piper": {
                "loaded": piper_loaded,
                "voices": [rec["canonical"] for rec in ordered if rec["engine"] == "piper"],
            },
        },
        "voices_dir": str(VOICES_DIR),
    }


def _handle_load():
    records = _scan_voices()
    voice = _pick_default_voice(records)
    if not voice:
        return {
            "ok": False,
            "error": "no voices available: add models\\voices\\<name>\\reference.wav (clone) "
            "or models\\voices\\<name>.onnx + <name>.onnx.json (piper)",
        }
    rec, err = _resolve_voice(voice, records)
    if rec is None:
        return {"ok": False, "error": err or "default voice not found"}
    try:
        if rec["engine"] == "xtts":
            _check_reference(rec["ref"])
            _ensure_xtts_loaded()
        else:
            _ensure_piper_voice(rec)
    except Exception as exc:
        log("load failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"load failed: {exc}"}
    payload = _ping_payload()
    payload["loaded"] = True
    return payload


def _handle_request(req):
    if not isinstance(req, dict):
        return {"ok": False, "error": "request must be a JSON object"}, False
    cmd = req.get("cmd")
    if cmd is None:
        return {"ok": False, "error": "unknown request: expected 'cmd' (ping/load/say/unload/quit)"}, False
    name = str(cmd).strip().lower()
    if name == "ping":
        return _ping_payload(), False
    if name == "load":
        return _handle_load(), False
    if name == "say":
        return _handle_say(req), False
    if name == "unload":
        return {"ok": True, "loaded": False, "unloaded": bool(_unload_all("command"))}, False
    if name == "quit":
        return {"ok": True}, True
    return {"ok": False, "error": f"unknown cmd: {cmd}"}, False


def main():
    global _default_voice, _default_rate, _default_volume, _output_device
    protocol = _init_stdio()
    try:
        # PortAudio/WASAPI инициализируем в главном потоке: иначе выбор устройства вывода
        # (WASAPI) в фоновом потоке предзагрузки ломает воспроизведение в главном потоке.
        import sounddevice  # noqa: F401
    except Exception as exc:
        log(f"sounddevice import failed: {exc}")
    _default_rate = _parse_rate(os.environ.get("TTS_RATE"), DEFAULT_RATE)
    _default_volume = _parse_volume(os.environ.get("TTS_VOLUME"), DEFAULT_VOLUME)
    _output_device = _parse_output_device(os.environ.get("TTS_OUTPUT_DEVICE"))
    records = _scan_voices()
    _default_voice = _pick_default_voice(records, warn=True)
    idle_sec = _read_idle_sec()
    log(
        f"started: engine={ENGINE} voice={_default_voice or '(none)'} rate={_default_rate:g} "
        f"volume={_default_volume:g} "
        f"voices={_voice_list(records)} voices_dir={VOICES_DIR} xtts_dir={XTTS_DIR} "
        f"xtts_model_present={_xtts_model_present()} idle_unload={idle_sec:g}s"
    )
    requests = queue.Queue()
    reader = threading.Thread(target=_stdin_reader, args=(requests,), name="stdin-reader", daemon=True)
    reader.start()
    if _stdin_is_pipe():
        preload = threading.Thread(target=_preload_imports, name="preload", daemon=True)
        preload.start()
    last_say = time.monotonic()
    try:
        while True:
            timeout = None
            if _any_loaded() and idle_sec > 0:
                timeout = max(0.0, idle_sec - (time.monotonic() - last_say))
            try:
                kind, payload = requests.get(timeout=timeout)
            except queue.Empty:
                if _any_loaded() and idle_sec > 0 and time.monotonic() - last_say >= idle_sec:
                    log(f"no say for {idle_sec:g}s, unloading models")
                    _unload_all("idle")
                continue
            if kind == "eof":
                log("stdin closed, exiting")
                break
            text = (payload or "").strip().lstrip("\ufeff")
            if not text:
                continue
            log(f"request: {text[:200]}")
            try:
                req = json.loads(text)
            except Exception as exc:
                _send(protocol, {"ok": False, "error": f"invalid json: {exc}"})
                continue
            try:
                resp, should_quit = _handle_request(req)
            except Exception as exc:
                log("request failed:\n" + traceback.format_exc())
                resp, should_quit = {"ok": False, "error": f"internal error: {exc}"}, False
            cmd_name = str(req.get("cmd") or "").strip().lower() if isinstance(req, dict) else ""
            if cmd_name in ("say", "load"):
                last_say = time.monotonic()
            if resp is not None:
                _send(protocol, resp)
            if should_quit:
                break
    except KeyboardInterrupt:
        pass
    finally:
        _unload_all("exit")
        _cleanup_runtime_dir()
        log("stopped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
