"""Постоянно живущий ASR-воркер GigaAM (JSON-lines через stdin/stdout)."""

import gc
import json
import os
import queue
import re
import sys
import threading
import time
import traceback
import wave
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
CACHE_DIR = Path(os.environ.get("GIGAAM_CACHE") or (BASE_DIR / "models" / "gigaam_cache"))
if not CACHE_DIR.is_absolute():
    CACHE_DIR = (BASE_DIR / CACHE_DIR).resolve()

os.environ.setdefault("GIGAAM_CACHE", str(CACHE_DIR))

DEFAULT_MODEL = "v3_rnnt"
DEFAULT_DEVICE = "cpu"
DEFAULT_IDLE_UNLOAD_SEC = 300.0
SAMPLE_RATE = 16000
MAX_SEGMENT_SEC = 28.0
MIN_AUDIO_SAMPLES = 400
SPLIT_FRAME = 160

MODEL_NAME = (os.environ.get("GIGAAM_MODEL") or DEFAULT_MODEL).strip() or DEFAULT_MODEL
DEVICE_ENV = (os.environ.get("GIGAAM_DEVICE") or DEFAULT_DEVICE).strip().lower() or DEFAULT_DEVICE

_model = None
_resolved_device = None


def log(message):
    try:
        print(f"[asr_worker {time.strftime('%H:%M:%S')}] {message}", file=sys.stderr, flush=True)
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


def _preload_imports():
    try:
        t0 = time.perf_counter()
        import numpy  # noqa: F401
        import torch  # noqa: F401
        import torchaudio.functional  # noqa: F401
        import soundfile  # noqa: F401
        import sentencepiece  # noqa: F401
        import gigaam  # noqa: F401

        log(f"libraries preloaded in {time.perf_counter() - t0:.2f}s")
    except Exception as exc:
        log(f"library preload failed: {exc}")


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


def _resolve_device():
    global _resolved_device
    if _resolved_device is not None:
        return _resolved_device
    want = (os.environ.get("GIGAAM_DEVICE") or DEFAULT_DEVICE).strip().lower() or DEFAULT_DEVICE
    device = "cpu"
    if want == "cpu":
        device = "cpu"
    elif want in ("auto", "cuda", "gpu") or want.startswith("cuda:"):
        available = False
        try:
            import torch

            available = bool(torch.cuda.is_available())
        except Exception as exc:
            log(f"torch unavailable while resolving device: {exc}")
        if available:
            device = "cuda" if want in ("auto", "cuda", "gpu") else want
        else:
            if want != "auto":
                log(f"GIGAAM_DEVICE={want!r} is unavailable (CUDA not found), falling back to cpu")
            device = "cpu"
    else:
        log(f"unknown GIGAAM_DEVICE={want!r}, using cpu")
    _resolved_device = device
    return device


def _ensure_model():
    global _model
    if _model is not None:
        return _model
    device = _resolve_device()
    import gigaam

    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    root = _ascii_path(CACHE_DIR)
    t0 = time.perf_counter()
    log(f"loading model {MODEL_NAME} on {device} (cache: {root})")
    model = gigaam.load_model(
        MODEL_NAME,
        fp16_encoder=(device != "cpu"),
        device=device,
        download_root=root,
    )
    _model = model
    log(f"model {MODEL_NAME} loaded in {time.perf_counter() - t0:.2f}s (device={device})")
    return _model


def _unload_model(reason=""):
    global _model
    if _model is None:
        return False
    _model = None
    gc.collect()
    try:
        import torch

        if torch.cuda.is_available():
            torch.cuda.empty_cache()
    except Exception:
        pass
    mine = _current_rss_mb()
    suffix = f" ({reason})" if reason else ""
    log(f"model unloaded{suffix}" + (f", rss={mine:.0f} MB" if mine else ""))
    return True


def _current_rss_mb():
    try:
        import psutil

        return psutil.Process().memory_info().rss / (1024 * 1024)
    except Exception:
        return 0.0


def _read_wav(path):
    import numpy as np
    import torch

    rate = SAMPLE_RATE
    try:
        with wave.open(str(path), "rb") as wav:
            channels = wav.getnchannels()
            width = wav.getsampwidth()
            rate = wav.getframerate()
            frames = wav.getnframes()
            comp = wav.getcomptype()
            raw = wav.readframes(frames)
        if comp != "NONE":
            raise wave.Error(f"unsupported compression: {comp}")
        if channels < 1 or width not in (1, 2, 3, 4) or rate <= 0:
            raise wave.Error(f"unsupported format: channels={channels}, width={width}, rate={rate}")
        if width == 1:
            x = (np.frombuffer(raw, dtype=np.uint8).astype(np.float32) - 128.0) / 128.0
        elif width == 2:
            x = np.frombuffer(raw, dtype="<i2").astype(np.float32) / 32768.0
        elif width == 3:
            b = np.frombuffer(raw, dtype=np.uint8)
            b = b[: (len(b) // 3) * 3].reshape(-1, 3).astype(np.int32)
            v = b[:, 0] | (b[:, 1] << 8) | (b[:, 2] << 16)
            v = np.where(v >= 0x800000, v - 0x1000000, v)
            x = v.astype(np.float32) / 8388608.0
        else:
            x = np.frombuffer(raw, dtype="<i4").astype(np.float32) / 2147483648.0
        if channels > 1:
            usable = (len(x) // channels) * channels
            x = x[:usable].reshape(-1, channels).mean(axis=1)
    except Exception as wave_error:
        try:
            import soundfile as sf

            data, rate = sf.read(str(path), dtype="float32", always_2d=True)
            x = data.mean(axis=1) if data.shape[1] > 1 else data[:, 0]
        except Exception as sf_error:
            raise ValueError(f"wave: {wave_error}; soundfile: {sf_error}") from sf_error
    tensor = torch.from_numpy(np.ascontiguousarray(x, dtype=np.float32))
    if tensor.numel() and int(rate) != SAMPLE_RATE:
        import torchaudio.functional as AF

        tensor = AF.resample(tensor, int(rate), SAMPLE_RATE)
    return tensor.contiguous()


def _split_long(audio):
    limit = int(MAX_SEGMENT_SEC * SAMPLE_RATE)
    total = int(audio.numel())
    if total <= limit:
        return [audio]
    import torch

    win = 15
    n_frames = total // SPLIT_FRAME
    energy = audio[: n_frames * SPLIT_FRAME].reshape(n_frames, SPLIT_FRAME).pow(2).mean(dim=1)
    segments = []
    start = 0
    while total - start > limit:
        search_lo = max(start + SAMPLE_RATE, start + limit - 6 * SAMPLE_RATE)
        f_lo = max(0, search_lo // SPLIT_FRAME)
        f_hi = min(n_frames, (start + limit) // SPLIT_FRAME)
        cut = start + limit
        if f_hi > f_lo:
            chunk = energy[f_lo:f_hi]
            if chunk.numel() > win:
                smooth = torch.nn.functional.avg_pool1d(chunk.view(1, 1, -1), win, 1).view(-1)
                idx = int(torch.argmin(smooth).item()) + win // 2
            else:
                idx = int(torch.argmin(chunk).item())
            candidate = (f_lo + idx) * SPLIT_FRAME
            if candidate > start + SAMPLE_RATE // 2:
                cut = min(candidate, total)
        segments.append(audio[start:cut])
        start = cut
    if start < total:
        segments.append(audio[start:total])
    return segments


def _transcribe(model, audio):
    import torch
    import gigaam

    device = _resolve_device()
    dual = isinstance(model, gigaam.GigaAMDualASR)
    parts = []
    with torch.inference_mode():
        for segment in _split_long(audio):
            if segment.numel() == 0:
                continue
            wav = segment.to(device=device, dtype=torch.float32).unsqueeze(0)
            length = torch.full([1], wav.shape[-1], device=device)
            encoded, encoded_len = model.forward(wav, length)
            decoded = model._decode(encoded, encoded_len, length, False)
            if dual:
                items = decoded.get("raw") or decoded.get("e2e") or next(iter(decoded.values()))
                text = items[0][0] if items else ""
            else:
                text = decoded[0][0]
            text = (text or "").strip()
            if text:
                parts.append(text)
    return " ".join(parts)


def _clean_text(text):
    text = re.sub(r"\s+", " ", str(text or "")).strip()
    if not text:
        return ""
    text = re.sub(r"\s+([.,!?;:…])", r"\1", text)
    text = re.sub(r"[\s.,!?;:…]+$", "", text)
    return text.strip()


def _handle_wav(path):
    t0 = time.perf_counter()
    if not isinstance(path, str) or not path.strip():
        return {"ok": False, "error": "wav path is empty or not a string"}
    wav_path = Path(path.strip().strip('"'))
    if not wav_path.is_file():
        return {"ok": False, "error": f"file not found: {path}"}
    try:
        audio = _read_wav(wav_path)
    except Exception as exc:
        log(f"wav read failed for {wav_path}: {exc}")
        return {"ok": False, "error": f"failed to read wav: {exc}"}
    if audio.numel() == 0:
        return {"ok": False, "error": "wav file has no audio samples"}
    if audio.numel() < MIN_AUDIO_SAMPLES:
        return {
            "ok": True,
            "text": "",
            "elapsed": round(time.perf_counter() - t0, 3),
            "device": _resolve_device(),
            "model": MODEL_NAME,
        }
    try:
        model = _ensure_model()
    except Exception as exc:
        log("model load failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"model load failed: {exc}"}
    t_infer = time.perf_counter()
    try:
        text = _transcribe(model, audio)
    except Exception as exc:
        log("transcription failed:\n" + traceback.format_exc())
        return {"ok": False, "error": f"transcription failed: {exc}"}
    infer_s = time.perf_counter() - t_infer
    text = _clean_text(text)
    elapsed = round(time.perf_counter() - t0, 3)
    log(
        f"wav={wav_path.name} dur={audio.numel() / SAMPLE_RATE:.2f}s "
        f"infer={infer_s:.3f}s total={elapsed:.3f}s text={text!r}"
    )
    return {
        "ok": True,
        "text": text,
        "elapsed": elapsed,
        "device": _resolve_device(),
        "model": MODEL_NAME,
    }


def _handle_request(req):
    if not isinstance(req, dict):
        return {"ok": False, "error": "request must be a JSON object"}, False
    cmd = req.get("cmd")
    if cmd is not None:
        name = str(cmd).strip().lower()
        if name == "ping":
            return {
                "ok": True,
                "loaded": _model is not None,
                "model": MODEL_NAME,
                "device": _resolve_device(),
            }, False
        if name == "unload":
            _unload_model("command")
            return {"ok": True, "loaded": False}, False
        if name == "quit":
            return {"ok": True}, True
        return {"ok": False, "error": f"unknown cmd: {cmd}"}, False
    if "wav" in req:
        return _handle_wav(req.get("wav")), False
    return {"ok": False, "error": "unknown request: expected 'wav' or 'cmd'"}, False


def _read_idle_sec():
    raw = os.environ.get("GIGAAM_IDLE_UNLOAD_SEC")
    if raw is None or not str(raw).strip():
        return DEFAULT_IDLE_UNLOAD_SEC
    try:
        value = float(str(raw).strip().replace(",", "."))
    except ValueError:
        log(f"invalid GIGAAM_IDLE_UNLOAD_SEC={raw!r}, using {DEFAULT_IDLE_UNLOAD_SEC:g}")
        return DEFAULT_IDLE_UNLOAD_SEC
    return max(0.0, value)


def main():
    protocol = _init_stdio()
    idle_sec = _read_idle_sec()
    log(f"started: model={MODEL_NAME} device={DEVICE_ENV} cache={CACHE_DIR} idle_unload={idle_sec:g}s")
    requests = queue.Queue()
    reader = threading.Thread(target=_stdin_reader, args=(requests,), name="stdin-reader", daemon=True)
    reader.start()
    if _stdin_is_pipe():
        preload = threading.Thread(target=_preload_imports, name="preload", daemon=True)
        preload.start()
    last_activity = time.monotonic()
    try:
        while True:
            timeout = None
            if _model is not None and idle_sec > 0:
                timeout = max(0.0, idle_sec - (time.monotonic() - last_activity))
            try:
                kind, payload = requests.get(timeout=timeout)
            except queue.Empty:
                if _model is not None and idle_sec > 0 and time.monotonic() - last_activity >= idle_sec:
                    log(f"no requests for {idle_sec:g}s, unloading model")
                    _unload_model("idle")
                    gc.collect()
                continue
            if kind == "eof":
                log("stdin closed, exiting")
                break
            text = (payload or "").strip().lstrip("\ufeff")
            if not text:
                continue
            log(f"request: {text[:200]}")
            last_activity = time.monotonic()
            try:
                req = json.loads(text)
            except Exception as exc:
                _send(protocol, {"ok": False, "error": f"invalid json: {exc}"})
                last_activity = time.monotonic()
                continue
            try:
                resp, should_quit = _handle_request(req)
            except Exception as exc:
                log("request failed:\n" + traceback.format_exc())
                resp, should_quit = {"ok": False, "error": f"internal error: {exc}"}, False
            if resp is not None:
                _send(protocol, resp)
            last_activity = time.monotonic()
            if should_quit:
                break
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
