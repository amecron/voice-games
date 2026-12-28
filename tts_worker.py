"""Постоянно живущий TTS-воркер Silero (JSON-lines через stdin/stdout, синтез на CPU)."""

import gc
import json
import math
import os
import queue
import re
import sys
import threading
import time
import traceback
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
CACHE_DIR = Path(os.environ.get("TTS_CACHE_DIR") or (BASE_DIR / "models" / "tts_cache"))
if not CACHE_DIR.is_absolute():
    CACHE_DIR = (BASE_DIR / CACHE_DIR).resolve()

ENGINE = "silero"
DEFAULT_VOICE = "baya"
DEFAULT_MODEL = "v5_ru.pt"
FALLBACK_MODEL = "v4_ru.pt"
SAMPLE_RATE = 48000
DEFAULT_RATE = 1.0
MIN_RATE = 0.5
MAX_RATE = 1.5
DEFAULT_VOLUME = 1.0
MIN_VOLUME = 0.0
MAX_VOLUME = 2.0
DEFAULT_IDLE_UNLOAD_SEC = 600.0
MAX_TEXT_CHARS = 500
PEAK_LIMIT = 0.97

KNOWN_VOICES = ["aidar", "baya", "kseniya", "eugene", "xenia"]

_model = None
_model_name = None
_default_voice = DEFAULT_VOICE
_default_rate = DEFAULT_RATE
_default_volume = DEFAULT_VOLUME
_play_device_logged = False
_output_device = None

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


def log(message):
    try:
        print(f"[tts_worker {time.strftime('%H:%M:%S')}] {message}", file=sys.stderr, flush=True)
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
        import scipy  # noqa: F401
        import torch  # noqa: F401

        log(f"libraries preloaded in {time.perf_counter() - t0:.2f}s")
    except Exception as exc:
        log(f"library preload failed: {exc}")


def _ascii_path(path):
    text = str(path)
    if text.isascii():
        return text
    if os.name == "nt":
        try:
            import ctypes

            buf = ctypes.create_unicode_buffer(4096)
            length = ctypes.windll.kernel32.GetShortPathNameW(text, buf, 4096)
            if length and buf.value and buf.value.isascii():
                return buf.value
        except Exception as exc:
            log(f"short path lookup failed: {exc}")
    return text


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


def _read_threads():
    raw = (os.environ.get("TTS_THREADS") or "").strip()
    if raw:
        try:
            value = int(raw)
            if value > 0:
                return value
        except ValueError:
            log(f"invalid TTS_THREADS={raw!r}, using auto")
    return max(1, min(8, os.cpu_count() or 4))


def _configured_model_name():
    name = (os.environ.get("TTS_MODEL") or DEFAULT_MODEL).strip() or DEFAULT_MODEL
    if not name.lower().endswith(".pt"):
        name += ".pt"
    return name


def _model_path():
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    name = _configured_model_name()
    path = CACHE_DIR / name
    if not path.is_file():
        alt = CACHE_DIR / FALLBACK_MODEL
        if name != FALLBACK_MODEL and alt.is_file():
            log(f"model {name} not found, using {FALLBACK_MODEL}")
            return alt
        raise FileNotFoundError(
            f"модель TTS не найдена: {path} (скачайте v5_ru.pt с https://models.silero.ai/models/tts/ru/v5_ru.pt)"
        )
    return path


def _list_voices(model=None):
    if model is not None:
        try:
            voices = [str(v) for v in model.speakers if str(v) != "random"]
            if voices:
                return voices
        except Exception:
            pass
    return list(KNOWN_VOICES)


def _ensure_model():
    global _model, _model_name
    if _model is not None:
        return _model
    import torch

    try:
        torch.set_num_threads(_read_threads())
    except Exception:
        pass
    path = _model_path()
    ascii_model = _ascii_path(path)
    size_mb = path.stat().st_size / (1024 * 1024)
    t0 = time.perf_counter()
    log(f"loading {ENGINE} model {path.name} ({size_mb:.0f} MB) from {ascii_model}")
    imp = torch.package.PackageImporter(ascii_model)
    model = imp.load_pickle("tts_models", "model")
    model.to(torch.device("cpu"))
    _model = model
    _model_name = path.name
    log(f"model {path.name} loaded in {time.perf_counter() - t0:.2f}s, voices={_list_voices(model)}")
    return _model


def _unload_model(reason=""):
    global _model, _model_name
    if _model is None:
        return False
    _model = None
    _model_name = None
    gc.collect()
    log("model unloaded" + (f" ({reason})" if reason else ""))
    return True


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


def _xml_escape(text):
    return text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def _rate_to_prosody(rate):
    if rate <= 0.65:
        return "x-slow"
    if rate <= 0.92:
        return "slow"
    if rate <= 1.12:
        return None
    if rate <= 1.35:
        return "fast"
    return "x-fast"


def _synthesize(model, text, voice, rate):
    prosody = _rate_to_prosody(rate)
    if prosody:
        ssml = f'<speak><prosody rate="{prosody}">{_xml_escape(text)}</prosody></speak>'
        audio = model.apply_tts(ssml_text=ssml, speaker=voice, sample_rate=SAMPLE_RATE)
    else:
        audio = model.apply_tts(text=text, speaker=voice, sample_rate=SAMPLE_RATE)
    return audio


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


def _handle_say(req):
    import numpy as np

    t0 = time.perf_counter()
    text_raw = req.get("text")
    if not isinstance(text_raw, str) or not text_raw.strip():
        return {"ok": False, "error": "text is empty or not a string"}
    voice_raw = req.get("voice")
    if voice_raw is None or (isinstance(voice_raw, str) and not voice_raw.strip()):
        voice = _default_voice
    elif isinstance(voice_raw, str):
        voice = voice_raw.strip().lower()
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
            "error": "no speakable text: Silero is Russian-only (Cyrillic); "
            "Latin letters and digits are ignored — pass Russian pronunciation (e.g. 'Дедлок')",
        }
    try:
        model = _ensure_model()
    except Exception as exc:
        log("model load failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"model load failed: {exc}"}
    voices = _list_voices(model)
    if voice not in voices:
        return {"ok": False, "error": f"unknown voice {voice!r}; available: {', '.join(voices)}"}
    t_synth = time.perf_counter()
    try:
        audio = _synthesize(model, text, voice, rate)
    except Exception as exc:
        log("synthesis failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"synthesis failed: {exc}"}
    synth = time.perf_counter() - t_synth
    samples = np.asarray(audio.detach().cpu().float().numpy(), dtype=np.float32).reshape(-1)
    if samples.size == 0:
        return {"ok": False, "error": "synthesis returned no audio"}
    peak = float(np.max(np.abs(samples)))
    if peak > PEAK_LIMIT:
        samples = (samples * (0.95 / peak)).astype(np.float32)
    if volume != 1.0:
        samples = np.clip(samples * volume, -1.0, 1.0).astype(np.float32)
    duration = samples.size / float(SAMPLE_RATE)
    t_play = time.perf_counter()
    try:
        _play_audio(samples, SAMPLE_RATE, device=out_device)
    except Exception as exc:
        log("playback failed:\n" + traceback.format_exc())
        return {
            "ok": False,
            "error": f"playback failed: {exc}",
            "text": text,
            "voice": voice,
            "synth": round(synth, 3),
            "duration": round(duration, 3),
        }
    play = time.perf_counter() - t_play
    elapsed = time.perf_counter() - t0
    log(
        f"say voice={voice} rate={rate:g} volume={volume:g} chars={len(text)} synth={synth:.3f}s "
        f"play={play:.3f}s dur={duration:.2f}s total={elapsed:.3f}s text={text!r}"
    )
    return {
        "ok": True,
        "text": text,
        "voice": voice,
        "elapsed": round(elapsed, 3),
        "duration": round(duration, 3),
        "synth": round(synth, 3),
        "rate": rate,
        "volume": volume,
    }


def _handle_request(req):
    if not isinstance(req, dict):
        return {"ok": False, "error": "request must be a JSON object"}, False
    cmd = req.get("cmd")
    if cmd is None:
        return {"ok": False, "error": "unknown request: expected 'cmd' (ping/say/unload/quit)"}, False
    name = str(cmd).strip().lower()
    if name == "ping":
        return {
            "ok": True,
            "loaded": _model is not None,
            "voice": _default_voice,
            "voices": _list_voices(_model),
            "engine": ENGINE,
            "model": _model_name or _configured_model_name(),
            "device": "cpu",
            "rate": _default_rate,
        }, False
    if name == "say":
        return _handle_say(req), False
    if name == "load":
        try:
            model = _ensure_model()
            return {
                "ok": True,
                "loaded": True,
                "voice": _default_voice,
                "voices": _list_voices(model),
                "engine": ENGINE,
                "model": _model_name or _configured_model_name(),
                "device": "cpu",
                "rate": _default_rate,
            }, False
        except Exception as exc:
            log("load failed:\n" + traceback.format_exc())
            return {"ok": False, "error": f"model load failed: {exc}"}, False
    if name == "unload":
        _unload_model("command")
        return {"ok": True, "loaded": False}, False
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
    raw_voice = (os.environ.get("TTS_VOICE") or "").strip().lower()
    if raw_voice and raw_voice in KNOWN_VOICES:
        _default_voice = raw_voice
    else:
        if raw_voice:
            log(f"unknown TTS_VOICE={raw_voice!r}, using {DEFAULT_VOICE}")
        _default_voice = DEFAULT_VOICE
    _default_rate = _parse_rate(os.environ.get("TTS_RATE"), DEFAULT_RATE)
    _default_volume = _parse_volume(os.environ.get("TTS_VOLUME"), DEFAULT_VOLUME)
    _output_device = _parse_output_device(os.environ.get("TTS_OUTPUT_DEVICE"))
    idle_sec = _read_idle_sec()
    log(
        f"started: engine={ENGINE} model={_configured_model_name()} voice={_default_voice} "
        f"rate={_default_rate:g} volume={_default_volume:g} cache={CACHE_DIR} idle_unload={idle_sec:g}s"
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
            if _model is not None and idle_sec > 0:
                timeout = max(0.0, idle_sec - (time.monotonic() - last_say))
            try:
                kind, payload = requests.get(timeout=timeout)
            except queue.Empty:
                if _model is not None and idle_sec > 0 and time.monotonic() - last_say >= idle_sec:
                    log(f"no say for {idle_sec:g}s, unloading model")
                    _unload_model("idle")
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
            if isinstance(req, dict) and str(req.get("cmd") or "").strip().lower() == "say":
                last_say = time.monotonic()
            if resp is not None:
                _send(protocol, resp)
            if should_quit:
                break
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
