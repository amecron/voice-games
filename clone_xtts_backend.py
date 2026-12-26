import gc
import json
import math
import os
import sys
import time
import traceback
from pathlib import Path

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")

BASE_DIR = Path(__file__).resolve().parent
MODEL_DIR = Path(os.environ.get("VOICECLONE_XTTS_DIR") or (BASE_DIR / "models" / "voiceclone" / "xtts_v2"))
if not MODEL_DIR.is_absolute():
    MODEL_DIR = (BASE_DIR / MODEL_DIR).resolve()

REQUIRED_MODEL_FILES = (
    "config.json",
    "model.pth",
    "vocab.json",
    "speakers_xtts.pth",
    "dvae.pth",
    "mel_stats.pth",
)
SAMPLE_RATE = 24000
DEFAULT_RATE = 1.0
MIN_RATE = 0.5
MAX_RATE = 1.5
DEFAULT_THREADS = 8
MIN_REF_SEC = 3.0
MAX_REF_SEC = 30.0
MAX_LATENT_CACHE = 4
DEFAULT_LANGUAGE = "ru"

_tts = None
_model = None
_latent_cache = {}


def log(message):
    try:
        print(f"[clone_xtts_backend {os.getpid()} {time.strftime('%H:%M:%S')}] {message}", file=sys.stderr, flush=True)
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


def _read_threads():
    raw = (os.environ.get("TTS_THREADS") or os.environ.get("VOICECLONE_THREADS") or "").strip()
    if raw:
        try:
            value = int(raw)
            if value > 0:
                return value
        except ValueError:
            log(f"invalid TTS_THREADS={raw!r}, using auto")
    return max(1, min(DEFAULT_THREADS, os.cpu_count() or 4))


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


def _rss_mb():
    try:
        import psutil

        return round(psutil.Process().memory_info().rss / (1024 * 1024), 1)
    except Exception:
        return None


def _missing_model_files():
    return [name for name in REQUIRED_MODEL_FILES if not (MODEL_DIR / name).is_file()]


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
    return path, duration


def _ensure_model():
    global _tts, _model
    if _model is not None:
        return _model
    missing = _missing_model_files()
    if missing:
        raise FileNotFoundError(
            f"XTTS-v2 model files missing in {MODEL_DIR}: {', '.join(missing)} "
            "(download coqui/XTTS-v2 from HuggingFace into models\\voiceclone\\xtts_v2)"
        )
    import torch

    try:
        torch.set_num_threads(_read_threads())
    except Exception as exc:
        log(f"torch.set_num_threads failed: {exc}")
    t0 = time.perf_counter()
    log(f"loading XTTS-v2 from {MODEL_DIR} (threads={torch.get_num_threads()})")
    from TTS.api import TTS

    tts = TTS(
        model_path=str(MODEL_DIR / "model.pth"),
        config_path=str(MODEL_DIR / "config.json"),
        progress_bar=False,
        gpu=False,
    )
    _tts = tts
    _model = tts.synthesizer.tts_model
    log(f"XTTS-v2 loaded in {time.perf_counter() - t0:.2f}s, rss={_rss_mb()}MB")
    return _model


def _unload_model(reason=""):
    global _tts, _model
    if _tts is None and _model is None:
        _latent_cache.clear()
        return False
    _tts = None
    _model = None
    _latent_cache.clear()
    gc.collect()
    log("XTTS-v2 unloaded" + (f" ({reason})" if reason else ""))
    return True


def _get_latents(model, ref_path):
    stat = ref_path.stat()
    key = (str(ref_path), stat.st_mtime_ns, stat.st_size)
    cached = _latent_cache.get(key)
    if cached is not None:
        return cached, 0.0
    t0 = time.perf_counter()
    latents = model.get_conditioning_latents(str(ref_path))
    latency = time.perf_counter() - t0
    if len(_latent_cache) >= MAX_LATENT_CACHE:
        _latent_cache.pop(next(iter(_latent_cache)))
    _latent_cache[key] = latents
    return latents, latency


def _handle_say(req):
    import numpy as np
    import soundfile as sf

    t0 = time.perf_counter()
    text = req.get("text")
    if not isinstance(text, str) or not text.strip():
        return {"ok": False, "error": "text is empty or not a string"}
    text = text.strip()
    ref_raw = req.get("ref")
    if not isinstance(ref_raw, str) or not ref_raw.strip():
        return {"ok": False, "error": "ref is empty or not a string"}
    out_raw = req.get("out")
    if not isinstance(out_raw, str) or not out_raw.strip():
        return {"ok": False, "error": "out is empty or not a string"}
    out_path = Path(out_raw.strip())
    rate = _parse_rate(req.get("rate"), DEFAULT_RATE)

    try:
        ref_path, _ = _check_reference(ref_raw.strip())
    except Exception as exc:
        return {"ok": False, "error": str(exc)}

    was_loaded = _model is not None
    try:
        model = _ensure_model()
    except Exception as exc:
        log("model load failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"model load failed: {exc}"}

    t_synth = time.perf_counter()
    try:
        latents, latents_sec = _get_latents(model, ref_path)
        result = model.inference(
            text,
            DEFAULT_LANGUAGE,
            latents[0],
            latents[1],
            speed=rate,
            enable_text_splitting=True,
        )
    except Exception as exc:
        log("synthesis failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"synthesis failed: {exc}"}
    synth = time.perf_counter() - t_synth
    wav = np.asarray(result.get("wav"), dtype=np.float32).reshape(-1)
    if wav.size == 0:
        return {"ok": False, "error": "synthesis returned no audio"}
    try:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        sf.write(str(out_path), wav, SAMPLE_RATE, subtype="FLOAT")
    except Exception as exc:
        log("temp wav write failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"temp wav write failed: {exc}"}
    duration = wav.size / float(SAMPLE_RATE)
    peak = float(np.max(np.abs(wav)))
    rms = float(np.sqrt(np.mean(wav * wav)))
    rss = _rss_mb()
    elapsed = time.perf_counter() - t0
    log(
        f"say chars={len(text)} dur={duration:.2f}s synth={synth:.3f}s latents={latents_sec:.3f}s "
        f"total={elapsed:.3f}s loaded_now={not was_loaded} peak={peak:.3f} rss={rss}MB text={text[:100]!r}"
    )
    return {
        "ok": True,
        "out": str(out_path),
        "duration": round(duration, 3),
        "synth": round(synth, 3),
        "latents": round(latents_sec, 3),
        "sample_rate": SAMPLE_RATE,
        "peak": round(peak, 4),
        "rms": round(rms, 4),
        "rss_mb": rss,
        "loaded_now": not was_loaded,
        "elapsed": round(elapsed, 3),
    }


def _handle_request(req):
    if not isinstance(req, dict):
        return {"ok": False, "error": "request must be a JSON object"}, False
    cmd = req.get("cmd")
    if cmd is None:
        return {"ok": False, "error": "unknown request: expected 'cmd' (ping/load/say/unload/quit)"}, False
    name = str(cmd).strip().lower()
    if name == "ping":
        return {
            "ok": True,
            "loaded": _model is not None,
            "model": "xtts_v2",
            "device": "cpu",
            "rss_mb": _rss_mb(),
        }, False
    if name == "load":
        try:
            _ensure_model()
            return {"ok": True, "loaded": True, "model": "xtts_v2", "device": "cpu", "rss_mb": _rss_mb()}, False
        except Exception as exc:
            log("load failed:\n" + traceback.format_exc())
            return {"ok": False, "error": f"model load failed: {exc}"}, False
    if name == "say":
        return _handle_say(req), False
    if name == "unload":
        _unload_model("command")
        return {"ok": True, "loaded": False}, False
    if name == "quit":
        return {"ok": True}, True
    return {"ok": False, "error": f"unknown cmd: {cmd}"}, False


def main():
    protocol = _init_stdio()
    log(f"started: pid={os.getpid()} model_dir={MODEL_DIR} threads={_read_threads()}")
    try:
        for line in sys.stdin:
            text = (line or "").strip().lstrip("\ufeff")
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
            if resp is not None:
                _send(protocol, resp)
            if should_quit:
                break
    except KeyboardInterrupt:
        pass
    finally:
        log("stdin closed, exiting")
        _unload_model("exit")
    return 0


if __name__ == "__main__":
    sys.exit(main())
