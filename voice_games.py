# -*- coding: utf-8 -*-
"""Голосовое управление играми (офлайн-распознавание речи Vosk).

Программа спит и ждёт кодовое слово (по умолчанию «Джарвис»). Команды после него:
  «Джарвис, запусти <игра>» / «открой <игра>» / «включи <игра>» / «поиграем в <игра>»
  «Джарвис, закрой <игра>» / «выключи <игра>» / «выруби <игра>» / «заверши <игра>»
  «Джарвис, закрой все игры», «какие игры», «что запущено», «во что я играл»
  «Джарвис, предложи категории» / «во что мне сегодня поиграть» → выбор категории → пара игр
  «Джарвис, выход» — завершить программу
"""

import argparse
import base64
import ctypes
import glob
import json
import os
import queue
import random
import re
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.request
import wave
from collections import Counter
from datetime import datetime
from difflib import SequenceMatcher
from pathlib import Path

try:
    import psutil
except ImportError:  # pragma: no cover
    psutil = None

BASE_DIR = Path(__file__).resolve().parent
MODEL_DIR = BASE_DIR / "models" / "vosk-model-small-ru-0.22"
GAMES_FILE = BASE_DIR / "games.json"
HISTORY_FILE = BASE_DIR / "history.json"
LOG_FILE = BASE_DIR / "voice_games.log"
TIMERS_FILE = BASE_DIR / "timers.json"
REMINDER_POPUP_SCRIPT = BASE_DIR / "reminder_popup.py"
REMINDER_POPUP_DURATION_SEC = 30.0

IS_WINDOWS = os.name == "nt"
CREATE_NO_WINDOW = 0x08000000
DETACHED_PROCESS = 0x00000008
CREATE_NEW_PROCESS_GROUP = 0x00000200

CYR_RE = re.compile(r"[а-яё]", re.I)
LAT_RE = re.compile(r"[a-z]", re.I)

DEFAULT_SETTINGS = {
    "wake_words": ["джарвис"],
    "require_wake_word": False,
    "mic_device": None,
    "mic_device_name": "",
    "output_device": None,
    "output_device_name": "",
    "voice_reply": True,
    "use_grammar": False,
    "close_timeout_sec": 5,
    "speech_rate": 1,
    "use_gigaam": True,
    "gigaam_model": "v3_rnnt",
    "gigaam_device": "cpu",
    "gigaam_idle_unload_sec": 45,
    "use_llm": True,
    "ollama_url": "http://127.0.0.1:11434",
    "ollama_model": "qwen3:4b-instruct-2507-q4_K_M",
    "ollama_timeout_sec": 20,
    "ollama_keep_alive": "3m",
    "ollama_autostart": True,
    "tts_engine": "auto",
    "tts_voice": "baya",
    "tts_rate": 1.0,
    "tts_volume": 1.0,
    "tts_idle_unload_sec": 600,
    "speech_gender": "auto",
    "standby_mode": True,
    "standby_wake_on_command": False,
    "standby_awake_sec": 30,
    "wake_ack": "Слушаю",
    "auto_listen": True,
    "ignored_keys": [],
}

TTS_VOLUME_MIN = 0.0
TTS_VOLUME_MAX = 2.0
TTS_VOLUME_DEFAULT = 1.0


def clamp_tts_volume(value, default=TTS_VOLUME_DEFAULT):
    """Громкость TTS: 0.0 (тишина) … 1.0 (100%, как было) … 2.0 (200%)."""
    if value is None or (isinstance(value, str) and not value.strip()):
        return default
    try:
        vol = float(str(value).strip().replace(",", "."))
    except (TypeError, ValueError):
        return default
    if vol != vol or vol in (float("inf"), float("-inf")):
        return default
    return max(TTS_VOLUME_MIN, min(TTS_VOLUME_MAX, vol))


# ----------------------------------------------------------------------------
# Звуковые устройства: выбор микрофона и устройства вывода (наушники/колонки)
# ----------------------------------------------------------------------------

AUDIO_HOSTAPI_PREFERENCE = ("Windows WASAPI", "Windows DirectSound", "MME", "Windows WDM-KS")


def _audio_norm_name(name):
    return re.sub(r"\s+", " ", str(name or "")).strip().lower()


def list_audio_devices():
    """Микрофоны (inputs) и устройства вывода (outputs) для выбора в настройках.

    Возвращает {"ok": True, "inputs": [...], "outputs": [...], "devices": [...]}
    или {"ok": False, "error": "..."} — тогда списки пустые.
    Запись: index (номер для sounddevice), name, hostapi, is_default, channels, kind.
    В inputs/outputs попадают устройства предпочтительного API (Windows WASAPI,
    иначе DirectSound/MME) без дублей — те же названия, что в настройках Windows.
    """
    empty = {"ok": False, "error": "", "inputs": [], "outputs": [], "devices": []}
    try:
        import sounddevice as sd
    except Exception as exc:  # noqa: BLE001
        return dict(empty, error=f"sounddevice недоступен: {exc}")
    try:
        raw_devices = list(sd.query_devices())
        hostapis = list(sd.query_hostapis())
        default_dev = sd.default.device
        try:
            default_in = default_dev[0]
            default_out = default_dev[1]
        except Exception:  # noqa: BLE001
            default_in = default_out = default_dev
    except Exception as exc:  # noqa: BLE001
        return dict(empty, error=f"Не удалось получить список устройств: {exc}")

    def hostapi_name(api_index):
        try:
            return str((hostapis[int(api_index)] or {}).get("name") or "")
        except Exception:  # noqa: BLE001
            return ""

    def default_name(dev_index, kind):
        if dev_index is None:
            return ""
        try:
            info = sd.query_devices(int(dev_index), kind)
            return _audio_norm_name(info.get("name"))
        except Exception:  # noqa: BLE001
            return ""

    def build_entries(kind):
        key = "max_input_channels" if kind == "input" else "max_output_channels"
        entries = []
        for idx, dev in enumerate(raw_devices):
            try:
                channels = int(dev.get(key) or 0)
            except Exception:  # noqa: BLE001
                channels = 0
            if channels <= 0:
                continue
            name = str(dev.get("name") or f"Устройство {idx}").strip()
            entries.append({
                "index": int(idx),
                "name": name,
                "hostapi": hostapi_name(dev.get("hostapi", -1)),
                "channels": channels,
                "samplerate": float(dev.get("default_samplerate") or 0),
                "is_default": False,
                "kind": kind,
            })
        return entries

    def preferred(entries, kind):
        picked = []
        for api in AUDIO_HOSTAPI_PREFERENCE:
            api_items = [e for e in entries if e["hostapi"] == api]
            if api_items:
                picked = api_items
                break
        if not picked:
            picked = entries
        seen = set()
        out = []
        for item in picked:
            norm = _audio_norm_name(item["name"])
            if norm in seen:
                continue
            seen.add(norm)
            out.append(dict(item))
        dname = default_name(default_in if kind == "input" else default_out, kind)
        for item in out:
            item["is_default"] = bool(dname) and _audio_norm_name(item["name"]) == dname
        return out

    raw_inputs = build_entries("input")
    raw_outputs = build_entries("output")
    return {
        "ok": True,
        "error": "",
        "inputs": preferred(raw_inputs, "input"),
        "outputs": preferred(raw_outputs, "output"),
        "devices": raw_inputs + raw_outputs,
    }


def _audio_device_channels(index, kind):
    try:
        import sounddevice as sd
        info = sd.query_devices(int(index))
    except Exception:  # noqa: BLE001
        return 0
    key = "max_input_channels" if kind == "input" else "max_output_channels"
    try:
        return int(info.get(key) or 0)
    except Exception:  # noqa: BLE001
        return 0


def resolve_audio_device(index_value, name_value, kind="input"):
    """Номер устройства sounddevice по настройкам (название важнее номера).

    None — использовать системное устройство по умолчанию.
    """
    info = list_audio_devices()
    if not info.get("ok"):
        return None
    items = info.get("inputs" if kind == "input" else "outputs") or []
    wanted = _audio_norm_name(name_value)
    if wanted:
        for item in items:
            if _audio_norm_name(item.get("name")) == wanted:
                return int(item["index"])
        for item in items:
            norm = _audio_norm_name(item.get("name"))
            if wanted in norm or norm in wanted:
                return int(item["index"])
        for item in info.get("devices") or []:
            if item.get("kind") == kind and _audio_norm_name(item.get("name")) == wanted:
                return int(item["index"])
        return None
    if index_value is None or index_value == "" or isinstance(index_value, bool):
        return None
    try:
        idx = int(index_value)
    except (TypeError, ValueError):
        return None
    return idx if _audio_device_channels(idx, kind) > 0 else None


def resolve_input_device(settings):
    s = settings if isinstance(settings, dict) else {}
    return resolve_audio_device(s.get("mic_device"), s.get("mic_device_name"), "input")


def resolve_output_device(settings):
    s = settings if isinstance(settings, dict) else {}
    return resolve_audio_device(s.get("output_device"), s.get("output_device_name"), "output")


def describe_audio_device(index, kind="input"):
    """Название устройства по номеру (или «по умолчанию»)."""
    if index is None:
        return "по умолчанию"
    try:
        import sounddevice as sd
        info = sd.query_devices(int(index), kind)
        return str(info.get("name") or f"устройство {index}")
    except Exception:  # noqa: BLE001
        return f"устройство {index}"


def _play_wav_on_device(path, device=None):
    """Проигрывает WAV через sounddevice на выбранном устройстве (при сбое — на системном).

    Если устройство не принимает частоту WAV (WASAPI не ресемплирует), аудио
    пересчитывается под частоту устройства.
    """
    import numpy as np
    import sounddevice as sd
    with wave.open(str(path), "rb") as wf:
        channels = wf.getnchannels()
        width = wf.getsampwidth()
        rate = wf.getframerate()
        frames = wf.readframes(wf.getnframes())
    if width != 2:
        raise RuntimeError(f"неподдерживаемый формат WAV: {width * 8} бит")
    data = np.frombuffer(frames, dtype=np.int16).astype(np.float32) / 32768.0
    sig = data.reshape(-1, channels) if channels > 1 else data.reshape(-1, 1)
    attempts = [device, None] if device is not None else [None]
    last_error = None
    for dev in attempts:
        try:
            payload = sig[:, 0] if channels == 1 else sig
            sd.play(payload, rate, device=dev, blocking=True)
            return
        except Exception as exc:  # noqa: BLE001
            last_error = exc
        try:
            info = sd.query_devices(dev if dev is not None else sd.default.device[1], "output")
            target = int(round(float(info.get("default_samplerate") or 0)))
        except Exception:  # noqa: BLE001
            target = 0
        if target and target != rate and sig.size:
            n_out = max(1, int(round(sig.shape[0] * target / float(rate))))
            x_old = np.linspace(0.0, 1.0, num=sig.shape[0], endpoint=False)
            x_new = np.linspace(0.0, 1.0, num=n_out, endpoint=False)
            cols = [np.interp(x_new, x_old, sig[:, ch]).astype(np.float32) for ch in range(sig.shape[1])]
            resampled = cols[0] if sig.shape[1] == 1 else np.stack(cols, axis=1)
            try:
                sd.play(resampled, target, device=dev, blocking=True)
                return
            except Exception as exc2:  # noqa: BLE001
                last_error = exc2
        log(f"Не удалось проиграть WAV на устройстве {dev if dev is not None else 'по умолчанию'}: {last_error}")
    raise RuntimeError(f"не удалось воспроизвести звук: {last_error}")

# ----------------------------------------------------------------------------
# Служебные функции
# ----------------------------------------------------------------------------


SPEECH_GENDERS = [
    ("auto", "Авто (по голосу)"),
    ("male", "Мужской"),
    ("female", "Женский"),
    ("neutral", "Нейтральный"),
]

GENDER_LABELS_RU = {
    "male": "мужское",
    "female": "женское",
    "neutral": "нейтральное",
}

_MALE_VOICE_NAMES = {
    "aidar", "eugene", "dmitri", "dmitry", "aleksandr", "alexandr", "alexander",
    "ivan", "petr", "pavel", "sergey", "sergei", "maksim", "maxim", "nikita",
    "andrey", "andrei", "artem", "kirill", "mikhail", "roman", "denis", "anton",
    "vladimir", "boris", "oleg", "igor", "konstantin", "vasiliy", "vasili",
    "fedor", "yuri", "yuriy", "gleb", "danila", "timofey", "timofei", "egor",
    "matvey", "mark", "lev", "viktor", "grigoriy",
}
_FEMALE_VOICE_NAMES = {
    "baya", "kseniya", "xenia", "irina", "test_voice", "anna", "alena", "alyona",
    "ekaterina", "elena", "maria", "mariya", "olga", "tatiana", "tatyana",
    "svetlana", "natalia", "natalya", "julia", "yulia", "daria", "darya",
    "polina", "vera", "nadezhda", "lyubov", "lubov", "galina", "valentina",
    "oksana", "marina", "liza", "elizaveta", "kira", "milana", "vasilisa",
    "katya", "masha", "nastya", "alisa", "alina", "diana", "zhenya",
}


def normalize_speech_gender(value):
    """Приводит значение настройки склонения к auto/male/female/neutral."""
    s = str(value or "").strip().lower()
    if s in ("male", "m", "мужской", "мужское", "муж", "мужчина"):
        return "male"
    if s in ("female", "f", "женский", "женское", "жен", "женщина"):
        return "female"
    if s in ("neutral", "n", "нейтральный", "нейтральное", "нейтрал", "средний"):
        return "neutral"
    return "auto"


def voice_gender(voice):
    """Определяет род голоса по его id/имени (piper:dmitri → male, baya → female)."""
    raw = str(voice or "").strip().lower()
    name = raw.split(":", 1)[-1].strip()
    if not name:
        return "neutral"
    if name in _MALE_VOICE_NAMES:
        return "male"
    if name in _FEMALE_VOICE_NAMES:
        return "female"
    for token in ("dmitr", "aleksandr", "alexandr", "sergey", "sergei", "maksim",
                  "andrey", "andrei", "nikita", "artem", "kirill", "mikhail", "vladimir"):
        if token in name:
            return "male"
    for token in ("irina", "anna", "elena", "ekaterina", "maria", "olga", "tatiana",
                  "svetlana", "natalia", "julia", "yulia", "daria", "polina", "kseniya"):
        if token in name:
            return "female"
    return "neutral"


def resolve_speech_gender(settings):
    """Итоговое склонение: явный выбор из настроек или «авто» по выбранному голосу."""
    settings = settings or {}
    choice = normalize_speech_gender(settings.get("speech_gender", "auto"))
    if choice in ("male", "female", "neutral"):
        return choice
    engine = str(settings.get("tts_engine", "auto") or "auto").strip().lower()
    if engine == "sapi":
        return "female"
    return voice_gender(settings.get("tts_voice", "baya"))


def apply_speech_gender(text, gender):
    """Склоняет ответы ассистента от первого лица под выбранный род."""
    s = str(text or "")
    if not s:
        return s
    gender = normalize_speech_gender(gender)
    if gender == "auto":
        gender = "female"
    if gender == "male":
        s = s.replace("Привет! Я готова слушать команды.", "Привет! Я готов слушать команды.")
        s = s.replace("Не нашла игру ", "Не нашёл игру ")
        s = s.replace("Не нашла файл запуска ", "Не нашёл файл запуска ")
        s = s.replace("Пока ничего не запускала.", "Пока ничего не запускал.")
        s = s.replace("Я пока ничего не говорила.", "Я пока ничего не говорил.")
    elif gender == "neutral":
        s = s.replace("Привет! Я готова слушать команды.", "Привет! Могу слушать команды.")
        s = s.replace("Не нашла игру ", "Не удалось найти игру ")
        s = s.replace("Не нашла файл запуска ", "Не удалось найти файл запуска ")
        s = s.replace("Пока ничего не запускала.", "Пока ничего не запущено.")
        s = s.replace("Я пока ничего не говорил.", "Пока нечего повторять.")
        s = s.replace("Я пока ничего не говорила.", "Пока нечего повторять.")
    else:
        s = s.replace("Привет! Я готов слушать команды.", "Привет! Я готова слушать команды.")
        s = s.replace("Не нашёл игру ", "Не нашла игру ")
        s = s.replace("Не нашёл файл запуска ", "Не нашла файл запуска ")
        s = s.replace("Пока ничего не запускал.", "Пока ничего не запускала.")
        s = s.replace("Я пока ничего не говорил.", "Я пока ничего не говорила.")
    return s


def setup_console():
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass


def log(message):
    line = f"[{datetime.now().strftime('%H:%M:%S')}] {message}"
    try:
        print(line, flush=True)
    except Exception:
        pass
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as fh:
            fh.write(f"{datetime.now().strftime('%Y-%m-%d %H:%M:%S')} {message}\n")
    except OSError:
        pass


SESSION_TRACE_FILES = (
    LOG_FILE,
    HISTORY_FILE,
    BASE_DIR / "tts_worker.log",
    BASE_DIR / "asr_worker.log",
    BASE_DIR / "launcher_helper.log",
    BASE_DIR / "tts_clone_worker.log",
)

EMERGENCY_MARKER = "@@VOICE_GAMES_EMERGENCY@@"

GAME_LAUNCHER_PROCESS_NAMES = {
    "steam.exe", "epicgameslauncher.exe", "riotclientservices.exe", "riot client.exe",
    "riotclientcrashhandler.exe", "hoyoplay.exe", "eadesktop.exe", "ea.exe", "origin.exe",
    "ubisoftconnect.exe", "upc.exe", "ubisoftgamelauncher.exe", "battle.net.exe",
    "rockstargameslauncher.exe", "rockstarservice.exe", "galaxyclient.exe", "goggalaxy.exe",
    "kurolauncher.exe",
}


def snapshot_session_files():
    snap = {}
    for path in SESSION_TRACE_FILES:
        try:
            snap[path] = path.read_bytes() if path.is_file() else None
        except OSError:
            snap[path] = None
    return snap


def _session_launcher_names(games):
    names = set(GAME_LAUNCHER_PROCESS_NAMES)
    for game in (games or {}).values():
        if not isinstance(game, dict):
            continue
        for n in game.get("launcher_processes") or []:
            if n:
                names.add(str(n).lower())
        launch = game.get("launch") or {}
        lx = launch.get("launcher_exe")
        if lx:
            names.add(Path(str(lx)).name.lower())
    return names


def _processes_by_names(names):
    found = {}
    if psutil is None:
        return found
    for proc in psutil.process_iter(["pid", "name"]):
        try:
            info = proc.info or {}
            name = str(info.get("name") or "").lower()
            if name in names:
                found[int(info["pid"])] = proc
        except Exception:
            continue
    return found


def kill_process_tree(proc):
    try:
        children = proc.children(recursive=True)
    except Exception:
        children = []
    for child in children:
        try:
            child.kill()
        except Exception:
            pass
    for action in (proc.terminate, proc.kill):
        try:
            action()
            break
        except Exception:
            continue


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except FileNotFoundError:
        return default
    except (OSError, ValueError) as exc:
        raise SystemExit(f"Не удалось прочитать {path.name}: {exc}")


def save_json(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh, ensure_ascii=False, indent=2)
    os.replace(tmp, path)


def clean_title(title):
    t = title.replace("®", " ").replace("™", " ").replace("’", "'").replace("‘", "'")
    t = re.sub(r"\([^)]*\)", " ", t)
    t = re.sub(r"\s+", " ", t).strip()
    return t


def normalize_text(text):
    """Приводит фразу к нижнему регистру: только буквы, цифры и одиночные пробелы."""
    t = str(text).lower().replace("ё", "е")
    t = re.sub(r"[^0-9a-zа-я]+", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def dedupe(items):
    seen = set()
    out = []
    for item in items:
        k = normalize_text(item)
        if k and k not in seen:
            seen.add(k)
            out.append(item)
    return out


# ----------------------------------------------------------------------------
# Транслитерация английских названий для распознавания русской речью
# ----------------------------------------------------------------------------

WORD_RU = {
    "the": "зе", "of": "оф", "and": "энд", "night": "найт", "knight": "найт",
    "light": "лайт", "fight": "файт", "might": "майт", "right": "райт",
    "dead": "дед", "red": "ред", "redemption": "редемпшн", "life": "лайф",
    "left": "лефт", "four": "фо", "for": "фо", "two": "ту", "three": "фри",
    "five": "файв", "one": "ван", "zero": "зеро", "six": "сикс",
    "seven": "севен", "eight": "эйт", "nine": "найн", "ten": "тен",
    "edition": "эдишн", "director's": "директорс", "cut": "кат",
    "remake": "римейк", "original": "ориджинал", "soundtrack": "саундтрек",
    "game": "гейм", "online": "онлайн", "war": "вор", "world": "ворлд",
    "craft": "крафт", "valley": "вэлли", "hollow": "холлоу", "siege": "сидж",
    "half": "хаф", "episode": "эпизод", "ghost": "гост", "star": "стар",
    "super": "супер", "mega": "мега", "ultra": "ультра", "mini": "мини",
    "battle": "батл", "royale": "рояль", "call": "кол", "duty": "дьюти",
    "legend": "ледженд", "legends": "леджендс", "league": "лига",
    "stone": "стоун", "field": "филд", "force": "форс", "space": "спейс",
    "island": "айленд", "islands": "айлендс", "horizon": "хорайзон",
    "expedition": "экспедишн", "awakening": "авейкенинг", "party": "пати",
    "friends": "френдз", "with": "виз", "your": "ер", "escape": "эскейп",
    "from": "фром", "carry": "керри", "glass": "гласс", "please": "плиз",
    "king": "кинг", "spire": "спайр", "slay": "слей", "binding": "биндинг",
    "isaac": "айзек", "rebirth": "реберс", "rogue": "роуг", "legacy": "легейси",
    "don't": "донт", "starve": "старв", "together": "тугезер", "forest": "форест",
    "takes": "тейкс", "assassin's": "ассасинс", "creed": "крид",
    "black": "блэк", "flag": "флаг", "resynced": "ресинкд", "dying": "дайинг",
    "lies": "лайс", "director": "директор", "tsushima": "цусима",
    "clair": "клер", "obscur": "обскюр", "nos": "но", "vies": "ви",
    "en": "ан", "lumiere": "люмьер", "bonus": "бонус", "my": "май",
    "hero": "хиро", "rumble": "рамбл", "dark": "дарк", "queen": "квин",
    "tower": "тауэр", "lab": "лаб", "potion": "поушен", "craft": "крафт",
    "metro": "метро", "arizona": "аризона", "sunshine": "саншайн",
    "vr": "виар", "beat": "бит", "saber": "сейбер", "job": "джоб",
    "simulator": "симулятор", "we": "ви", "were": "вер", "here": "хир",
    "tomorrow": "туморроу", "apocalypse": "апокалипсис", "potato": "потейто",
    "moon": "мун", "sweepers": "свиперс", "forge": "фордж", "tax": "такс",
    "house": "хаус", "shot": "шот", "trick": "трик", "goddess": "годдес",
    "bloons": "блунс", "plateup": "плейт ап", "rounds": "раундс",
    "peglin": "пеглин", "deadlock": "дедлок", "noita": "нойта",
    "valheim": "вальхейм", "hades": "хадес", "magicka": "магика",
    "rematch": "рематч", "farlight": "фарлайт", "metro": "метро",
    "yapyap": "япяп", "bombanana": "бомбанана", "embr": "эмбр",
    "restory": "рестори", "chill": "чилл", "electronics": "электроникс",
    "repairs": "рипейрс", "tower": "тауэр", "lab": "лаб",
}

DIGIT_RU = {
    "0": "зеро", "1": "ван", "2": "ту", "3": "фри", "4": "фо",
    "5": "файв", "6": "сикс", "7": "севен", "8": "эйт", "9": "найн",
}

TRANSLIT_MULTI = [
    ("shch", "щ"), ("sch", "ш"), ("tch", "ч"), ("dge", "дж"), ("ch", "ч"),
    ("sh", "ш"), ("zh", "ж"), ("kh", "х"), ("ph", "ф"), ("th", "с"),
    ("ck", "к"), ("qu", "кв"), ("gh", "г"), ("wh", "в"), ("ya", "я"),
    ("yu", "ю"), ("yo", "йо"), ("ye", "е"), ("ee", "и"), ("oo", "у"),
    ("ea", "и"), ("ai", "ей"), ("ay", "ей"), ("ey", "ей"), ("oy", "ой"),
    ("ow", "оу"), ("ou", "ау"), ("ng", "нг"), ("nk", "нк"), ("cs", "кс"),
]
TRANSLIT_SINGLE = {
    "a": "а", "b": "б", "c": "к", "d": "д", "e": "е", "f": "ф", "g": "г",
    "h": "х", "i": "и", "j": "дж", "k": "к", "l": "л", "m": "м", "n": "н",
    "o": "о", "p": "п", "q": "к", "r": "р", "s": "с", "t": "т", "u": "у",
    "v": "в", "w": "в", "x": "кс", "y": "и", "z": "з",
}


def translit_word(word):
    w = word.lower().replace("'", "").replace("’", "")
    if w in WORD_RU:
        return WORD_RU[w]
    if w.isdigit():
        return " ".join(DIGIT_RU.get(ch, ch) for ch in w)
    out = []
    i = 0
    while i < len(w):
        for src, dst in TRANSLIT_MULTI:
            if w.startswith(src, i):
                out.append(dst)
                i += len(src)
                break
        else:
            out.append(TRANSLIT_SINGLE.get(w[i], w[i]))
            i += 1
    res = "".join(out)
    return res


def translit_title(title):
    t = clean_title(title).lower()
    t = re.sub(r"[^0-9a-z' ]+", " ", t)
    words = [translit_word(w) for w in t.split() if w]
    return normalize_text(" ".join(words))


def auto_aliases(title):
    t = clean_title(title)
    variants = [t]
    for sep in (" – ", " — ", " - "):
        if sep in t:
            variants.append(t.split(sep, 1)[0])
            break
    if ":" in t:
        variants.append(t.split(":", 1)[0])
    out = []
    for v in variants:
        v = v.strip()
        if len(v) < 3:
            continue
        ru = translit_title(v)
        if len(ru) >= 3:
            out.append(ru)
    return dedupe(out)


# ----------------------------------------------------------------------------
# Ручные алиасы (как игрок реально произносит названия)
# ----------------------------------------------------------------------------

MANUAL_ALIASES_BY_KEY = {
    "steam:730": ["кс", "кс 2", "кс2", "контра", "контру", "контра страйк", "контр страйк",
                  "контер страйк", "каунтер страйк", "контр-страйк", "кс го", "ксго", "cs2"],
    "manual:league_of_legends": ["лига легенд", "лига легендс", "лига", "лол", "лолку", "лигу легенд",
                                 "лига оф леджендс", "легенд оф леджендс", "league of legends"],
    "manual:valorant": ["валорант", "валарант", "валоранту", "вало", "лоран", "валоран", "волорант",
                        "валоред", "valorant"],
    "manual:minecraft": ["майнкрафт", "майн крафт", "майн", "майнкравт", "майкрафт", "майнкратам",
                         "minecraft", "тлаунчер", "т лаунчер", "тл", "майнкрафт та лончер"],
    "manual:osu_lazer": ["осу", "осу лазер", "осу лаунчер", "осю", "осью", "о су", "osu", "osu lazer"],
    "manual:vimeworld": ["вайм ворлд", "ваймворлд", "вайм", "вейм ворлд", "веймворлд", "во ворлд",
                         "вимеворлд", "vimeworld"],
    "epic:fortnite": ["фортнайт", "форт найт", "фортнайт", "фортнит", "фортни", "форта",
                      "батл рояль", "фортнайт батл рояль", "fortnite"],
}

MANUAL_ALIASES_BY_TITLE = {
    "counter-strike 2": ["кс", "кс 2", "кс2", "контра", "контру", "контра страйк", "контр страйк",
                         "контер страйк", "каунтер страйк", "кс го", "ксго", "cs2"],
    "hollow knight": ["холлоу найт", "холоу найт", "холом найт", "холлом найт", "холау найт",
                      "холлоу", "холоу", "hollow knight"],
    "hollow knight: silksong": ["силксонг", "силк сонг", "холлоу найт силксонг",
                                "холлоу найт силк сонг", "силк сонг"],
    "baldur's gate 3": ["балдурс гейт", "балдурс гейт 3", "балдурс гейт три", "балдур гейт",
                        "балдурас гейт", "балдур", "bg3"],
    "red dead redemption 2": ["ред дед редемпшн", "ред дед редемпшн 2", "ред дед", "рдр", "рдр 2",
                              "редемпшн", "red dead redemption"],
    "valheim": ["вальхейм", "валхейм", "валгейм", "валейм"],
    "hades": ["хадес", "хайдс", "hades"],
    "hades ii": ["хадес 2", "хадес два", "hades 2"],
    "left 4 dead 2": ["лефт фо дед", "лефт фо дед 2", "лефт фор дед", "лефт 4 дед", "лефт дед", "л4д2"],
    "resident evil 5": ["резидент ивел", "резидент ивел 5", "резидент ивел пять", "резидент 5",
                        "резидент пять", "резик 5", "резик пять", "ризик 5", "ризик пять",
                        "резек", "резек 5", "резек пять", "резек файв"],
    "resident evil 7 biohazard": ["резидент ивел 7", "резидент ивел семь", "резидент 7",
                                  "резидент семь", "резик 7", "резик семь", "ризик 7", "ризик семь",
                                  "резек", "резек 7", "резек семь", "резек сем", "резек сим",
                                  "резик сем", "ризик сем", "резидент ивел биохазард"],
    "the forest": ["форест", "зе форест", "де форест", "форрест", "the forest"],
    "it takes two": ["ит тейкс ту", "ит тейкс 2", "ит тейкс два", "ит тейкс"],
    "forza horizon 5": ["форза хорайзон", "форза хорайзон 5", "форза", "хорайзон", "форза хорайзн"],
    "assassin's creed": ["ассасин крид", "асасин крид", "ассасин", "асасин", "ассасинс крид"],
    "assassin's creed black flag resynced": ["ассасин крид блэк флаг", "блэк флаг", "черный флаг",
                                              "ассасин блэк флаг"],
    "atomic heart": ["атомик харт", "атомик хард", "атомное сердце"],
    "dying light": ["даинг лайт", "дайинг лайт", "дайин лайт", "дайнг лайт"],
    "dead space": ["дед спейс", "дэд спейс"],
    "dead island 2": ["дед айленд", "дед айленд 2", "дэд айленд"],
    "ghost of tsushima director's cut": ["гост оф цусима", "гоуст оф цусима", "гост оф тсушима",
                                          "цусима", "гоуст оф цушима"],
    "lies of p": ["лайс оф пи", "лайз оф пи", "лайс оф п", "лайз оф п"],
    "clair obscur: expedition 33": ["клер обскюр", "клер обскур", "клар обскюр", "экспедиция 33",
                                    "клер обскюр экспидишн 33", "clair obscur"],
    "clair obscur: expedition 33 – nos vies en lumière (bonus edition)": [
        "клер обскюр", "клер обскур", "клар обскюр", "экспедиция 33",
        "клер обскюр экспидишн 33", "clair obscur"],
    "stardew valley": ["стардью вэлли", "стардью вели", "стардью валли", "стардью", "стардю вэлли"],
    "don't starve": ["донт старв", "дон старв"],
    "don't starve together": ["донт старв тугеза", "донт старв тугезер", "донт старв вместе"],
    "the binding of isaac: rebirth": ["биндинг оф айзек", "биндинг оф исаак", "айзек", "айзек ребирс",
                                       "айзек реберс", "бинд оф айзек"],
    "rogue legacy": ["рог легейси", "роуг легейси", "рог легси"],
    "magicka 2": ["магика", "магика 2", "магика ту"],
    "beat saber": ["бит сейбер", "бит сабер", "бит сейбр"],
    "job simulator": ["джоб симулятор", "симулятор работы"],
    "rematch": ["рематч", "риматч", "ре матч", "rematch"],
    "farlight 84": ["фарлайт", "фарлайт 84", "фар лайт", "фарлайт восемьдесят четыре"],
    "my hero ultra rumble": ["май херо ультра рамбл", "май хиро ультра рамбл", "ультра рамбл", "май хиро"],
    "noita": ["нойта", "ноита"],
    "slay the spire 2": ["слей зе спайр", "слей зе спайр 2", "слей зе спайр ту", "спайр", "слей спайр"],
    "for the king": ["фор зе кинг"],
    "for the king ii": ["фор зе кинг 2", "фор зе кинг два"],
    "plateup!": ["плейт ап"],
    "rounds": ["раундс", "раундз"],
    "peglin": ["пеглин", "пэглин"],
    "deadlock": ["дедлок", "дэдлок", "deadlock", "дэдблэк", "дэдлэк", "дэндлэк", "дыдлэк",
                 "дыдблэк", "дыдлак", "детлок", "дедлек", "дедлэк", "дедлак", "дадлок",
                 "дидлок", "дид лок", "дед лог", "поддедлок", "дидлокс"],
    "the dark queen of mortholme": ["дарк квин оф морхолм", "морхолм", "темная королева"],
    "restory: chill electronics repairs": ["рестор", "рестори"],
    "tower lab": ["тауэр лаб", "башня лаборатория"],
    "metro awakening": ["метро авейкенинг", "метро", "metro awakening"],
    "arizona sunshine® vr remake": ["аризона саншайн", "аризона", "arizona sunshine"],
    "embr": ["эмбр", "ember"],
    "r.e.p.o.": ["репо", "р е п о"],
    "carry the glass": ["керри зе гласс", "керри зе глас", "неси стекло"],
    "yapyap": ["япяп", "яп яп"],
    "gamble with your friends": ["гамбл виз ёр френдс", "гамбл", "гамбл с друзьями"],
    "escape from yandere": ["эскейп фром яндере", "яндере", "побег от яндере"],
    "bombanana!": ["бомбанана", "бомба нана", "бомб анана"],
    "potato please": ["потейто плиз", "потэйто плиз", "картошка пожалуйста"],
    "moon sweepers": ["мун свиперс", "лунные уборщики"],
    "forge tax": ["фордж такс", "фордж факс"],
    "femboy futa house": ["фембой фута хаус"],
    "futa fucks femboys": ["фута факс фембоев"],
    "pukey goddess shot trick": ["пукей годдес шот трик"],
    "we were here tomorrow": ["ви вер хир туморроу", "ве вэр хеа туморроу", "мы были здесь завтра"],
    "apocalypse party": ["апокалипсис пати", "апокалипсис вечеринка"],
    "silver palace": ["сильвер палас", "силвер палас", "сильвер паласа", "силвер паласа",
                      "сильвер пэлас", "сильвер пэласа", "серебряный дворец", "сильвер",
                      "силвер", "silver palace"],
    "fpsaimtrainer": ["аим тренер", "фпс аим тренер", "аимтрейнер"],
    "kovaak's": ["ковакс", "ковак", "коввакс"],
    "bloons td 6": ["блунс тд 6", "блунс", "блунс тиди 6"],
    "uno": ["уно", "юно"],
    "hades original soundtrack": [],
}

# ----------------------------------------------------------------------------
# Музыкальные программы (запускаются и сразу начинают воспроизведение)
# ----------------------------------------------------------------------------

MUSIC_APP_DEFS = [
    {
        "key": "music:yandex_music",
        "title": "Яндекс Музыка",
        "exe_names": ["Яндекс Музыка.exe", "YandexMusic.exe", "yandexmusic.exe"],
        "dir_names": ["YandexMusic", "Yandex Music", "Яндекс Музыка"],
        "display_re": re.compile(r"яндекс\s*музык|yandex\s*music", re.I),
        "smtc_match": r"yandex|яндекс",
        "aliases": [
            "яндекс музыка", "яндекс музыку", "яндекс музыки", "яндекс муз", "яндексмузыка",
            "я музыка", "ямузыка", "я музыку", "музыка яндекс", "яндекс мьюзик", "яндекс мюзик",
            "yandex music", "я.музыка",
        ],
        "priority": 100,
    },
    {
        "key": "music:vk_music",
        "title": "VK Музыка",
        "exe_names": ["VK Музыка.exe", "VKMusic.exe", "vk_music.exe"],
        "dir_names": ["VK Музыка", "VK Music", "VKMusic"],
        "display_re": re.compile(r"vk\s*музык|vk\s*music", re.I),
        "smtc_match": r"vk|вконтакте|vkontakte",
        "aliases": ["вк музыка", "вк музыку", "вк муз", "вконтакте музыка", "vk музыка", "vk music"],
        "priority": 80,
    },
    {
        "key": "music:spotify",
        "title": "Spotify",
        "exe_names": ["Spotify.exe"],
        "dir_names": ["Spotify"],
        "display_re": re.compile(r"\bspotify\b", re.I),
        "smtc_match": r"spotify",
        "aliases": ["спотифай", "спотифи", "спотофай", "spotify", "спот"],
        "priority": 70,
    },
    {
        "key": "music:aimp",
        "title": "AIMP",
        "exe_names": ["AIMP.exe"],
        "dir_names": ["AIMP", "AIMP3"],
        "display_re": re.compile(r"\baimp\b", re.I),
        "smtc_match": r"aimp",
        "aliases": ["аимп", "аймп", "aimp"],
        "priority": 60,
    },
    {
        "key": "music:foobar2000",
        "title": "foobar2000",
        "exe_names": ["foobar2000.exe"],
        "dir_names": ["foobar2000"],
        "display_re": re.compile(r"foobar", re.I),
        "smtc_match": r"foobar",
        "aliases": ["фубар", "фубар 2000", "foobar", "foobar2000"],
        "priority": 55,
    },
    {
        "key": "music:winamp",
        "title": "Winamp",
        "exe_names": ["winamp.exe"],
        "dir_names": ["Winamp"],
        "display_re": re.compile(r"\bwinamp\b", re.I),
        "smtc_match": r"winamp",
        "aliases": ["винамп", "winamp"],
        "priority": 50,
    },
    {
        "key": "music:itunes",
        "title": "iTunes",
        "exe_names": ["iTunes.exe"],
        "dir_names": ["iTunes"],
        "display_re": re.compile(r"\bitunes\b", re.I),
        "smtc_match": r"itunes|apple",
        "aliases": ["айтюнс", "итюнс", "itunes"],
        "priority": 45,
    },
    {
        "key": "music:musicbee",
        "title": "MusicBee",
        "exe_names": ["MusicBee.exe"],
        "dir_names": ["MusicBee"],
        "display_re": re.compile(r"musicbee", re.I),
        "smtc_match": r"musicbee",
        "aliases": ["мьюзик би", "музык би", "musicbee"],
        "priority": 40,
    },
    {
        "key": "music:deezer",
        "title": "Deezer",
        "exe_names": ["Deezer.exe"],
        "dir_names": ["Deezer"],
        "display_re": re.compile(r"\bdeezer\b", re.I),
        "smtc_match": r"deezer",
        "aliases": ["дизер", "deezer"],
        "priority": 35,
    },
    {
        "key": "music:tidal",
        "title": "TIDAL",
        "exe_names": ["TIDAL.exe", "Tidal.exe"],
        "dir_names": ["TIDAL"],
        "display_re": re.compile(r"\btidal\b", re.I),
        "smtc_match": r"tidal",
        "aliases": ["тидал", "tidal"],
        "priority": 30,
    },
    {
        "key": "music:apple_music",
        "title": "Apple Music",
        "exe_names": ["AppleMusic.exe", "Apple Music.exe"],
        "dir_names": ["Apple Music", "AppleMusic"],
        "display_re": re.compile(r"apple\s*music", re.I),
        "smtc_match": r"apple.*music|applemusic",
        "aliases": ["эпл мьюзик", "эппл мьюзик", "эпл музыка", "apple music"],
        "priority": 30,
    },
]

for _music_def in MUSIC_APP_DEFS:
    _words = MANUAL_ALIASES_BY_KEY.setdefault(_music_def["key"], [])
    for _alias in _music_def.get("aliases") or []:
        if _alias not in _words:
            _words.append(_alias)

# ----------------------------------------------------------------------------
# Поиск установленных игр
# ----------------------------------------------------------------------------

NON_GAME_STEAM_IDS = {"228980", "250820", "431960", "4963920", "1206340", "2950840", "4227900"}
NON_GAME_NAME_RE = re.compile(
    r"(soundtrack|redistributable|steamworks|port sharing|steamvr|wallpaper engine|"
    r"benchmark|dedicated server|\bsdk\b|sound ?track|ost\b)",
    re.I,
)
STEAM_TITLE_FALLBACK = {"730": "Counter-Strike 2"}


def _acf_field(text, field):
    m = re.search(r'"%s"\s+"([^"]*)"' % re.escape(field), text)
    return m.group(1) if m else ""


def steam_root():
    try:
        import winreg
        for root, key in (
            (winreg.HKEY_CURRENT_USER, r"Software\Valve\Steam"),
            (winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\WOW6432Node\Valve\Steam"),
            (winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Valve\Steam"),
        ):
            try:
                with winreg.OpenKey(root, key) as k:
                    for val in ("SteamPath", "InstallPath"):
                        try:
                            p, _ = winreg.QueryValueEx(k, val)
                        except FileNotFoundError:
                            continue
                        path = Path(str(p))
                        if (path / "steamapps").exists() or (path / "steam.exe").exists():
                            return path
            except OSError:
                continue
    except ImportError:
        pass
    for p in (Path(r"C:\Program Files (x86)\Steam"), Path(r"C:\Program Files\Steam")):
        if (p / "steamapps").exists():
            return p
    return None


def steam_libraries(root):
    libs = []
    if not root:
        return libs
    vdf = root / "steamapps" / "libraryfolders.vdf"
    candidates = [root]
    if vdf.is_file():
        try:
            text = vdf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            text = ""
        for raw_path in re.findall(r'"path"\s+"([^"]+)"', text):
            candidates.append(Path(raw_path.replace("\\\\", "\\")))
        for raw_path in re.findall(r'^\s*"\d+"\s+"([A-Za-z]:[^"]+)"', text, re.M):
            candidates.append(Path(raw_path.replace("\\\\", "\\")))
    for p in candidates:
        try:
            if (p / "steamapps").is_dir():
                rp = p.resolve()
                if all(rp != x.resolve() for x in libs):
                    libs.append(rp)
        except OSError:
            continue
    return libs


def scan_steam():
    games = {}
    for lib in steam_libraries(steam_root()):
        sa = lib / "steamapps"
        try:
            manifests = sorted(sa.glob("appmanifest_*.acf"))
        except OSError:
            continue
        for mf in manifests:
            try:
                text = mf.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            appid = _acf_field(text, "appid") or mf.stem.split("_", 1)[-1]
            name = _acf_field(text, "name")
            installdir = _acf_field(text, "installdir")
            if not appid:
                continue
            if re.fullmatch(r"appid_\d+", name or ""):
                name = STEAM_TITLE_FALLBACK.get(appid) or installdir or name
            if not name:
                continue
            if appid in NON_GAME_STEAM_IDS or NON_GAME_NAME_RE.search(name):
                continue
            install = sa / "common" / installdir if installdir else None
            games[f"steam:{appid}"] = {
                "title": name,
                "source": "steam",
                "steam_id": appid,
                "install_dir": str(install) if install else "",
                "launch": {"type": "steam", "target": appid},
                "processes": [],
                "aliases": [],
                "installed": bool(install and install.exists()),
            }
    return games


EPIC_KNOWN_TITLES = {
    ("fn", "4fe75bbc5a674f4f9b356b5c90567da5"): "Fortnite",
}
EPIC_MANUAL_TITLE_HINTS = {
    ("4d49afde9c7542fbb755b3747005bcdc", "30c1a830cd2f4f3398bb4d4649f09267"): "Silver Palace",
}
EPIC_KNOWN_PROCESSES = {
    "fortnite": ["FortniteBootstrapper.exe", "FortniteLauncher.exe",
                 "FortniteClient-Win64-Shipping.exe", "FortniteClient-Win64-Shipping_EAC_EOS.exe"],
}


def _is_hash_id(value):
    return bool(re.fullmatch(r"[0-9a-fA-F]{16,}", str(value or "")))


def _epic_legacy_launch_target(target):
    """Старая ссылка вида com.epicgames.launcher://apps/Fortnite?... без namespace:itemId:artifactId."""
    t = str(target or "")
    prefix = "com.epicgames.launcher://apps/"
    if not t.startswith(prefix):
        return False
    rest = t[len(prefix):].split("?", 1)[0].strip("/")
    return len([part for part in rest.split(":") if part]) < 3


def _epic_launcher_exe():
    candidates = [
        Path(os.environ.get("LOCALAPPDATA", "")) / "Epic Games" / "Launcher" / "EpicGamesLauncher.exe",
        Path(os.environ.get("PROGRAMFILES", "")) / "Epic Games" / "Launcher" / "EpicGamesLauncher.exe",
        Path(os.environ.get("PROGRAMFILES(X86)", "")) / "Epic Games" / "Launcher" / "EpicGamesLauncher.exe",
    ]
    for path in candidates:
        try:
            if path.is_file():
                return path
        except OSError:
            continue
    return None


def _epic_shortcut_titles():
    """Названия Epic-игр из ярлыков .url: имя файла = название, в URL есть namespace:itemId:artifactId."""
    titles = {}
    roots = []
    if os.environ.get("USERPROFILE"):
        roots.append(Path(os.environ["USERPROFILE"]) / "Desktop")
    if os.environ.get("PUBLIC"):
        roots.append(Path(os.environ["PUBLIC"]) / "Desktop")
    if os.environ.get("APPDATA"):
        roots.append(Path(os.environ["APPDATA"]) / "Microsoft" / "Windows" / "Start Menu" / "Programs")
    if os.environ.get("PROGRAMDATA"):
        roots.append(Path(os.environ["PROGRAMDATA"]) / "Microsoft" / "Windows" / "Start Menu" / "Programs")
    pattern = re.compile(
        r"com\.epicgames\.launcher://apps/([0-9A-Za-z]+):([0-9A-Fa-f]{16,})(?::([0-9A-Za-z]+))?"
    )
    for root in roots:
        try:
            if not root.is_dir():
                continue
            files = list(root.rglob("*.url"))
        except OSError:
            continue
        for file in files:
            try:
                raw = file.read_bytes()
            except OSError:
                continue
            try:
                if raw.startswith(b"\xff\xfe") or raw.startswith(b"\xfe\xff") or b"\x00" in raw[:200]:
                    text = raw.decode("utf-16", errors="replace")
                else:
                    text = raw.decode("utf-8-sig", errors="replace")
            except Exception:
                continue
            m = pattern.search(text)
            if not m:
                continue
            key = (m.group(1).lower(), m.group(2).lower())
            name = file.stem.strip()
            if name and key not in titles:
                titles[key] = name
    return titles


def _epic_display_title(namespace, item_id, artifact_id, install_dir, shortcut_titles):
    key = (str(namespace or "").lower(), str(item_id or "").lower())
    if key in shortcut_titles:
        return shortcut_titles[key]
    if key in EPIC_MANUAL_TITLE_HINTS:
        return EPIC_MANUAL_TITLE_HINTS[key]
    if key in EPIC_KNOWN_TITLES:
        return EPIC_KNOWN_TITLES[key]
    if artifact_id and not _is_hash_id(artifact_id) and "_" not in artifact_id:
        return artifact_id
    if install_dir:
        name = Path(install_dir).name
        for suffix in ("LauncherEpic", "Launcher"):
            if name.endswith(suffix) and len(name) > len(suffix):
                name = name[: -len(suffix)]
        name = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name).strip()
        if name:
            return name
    return artifact_id or item_id or "Epic Game"


def _epic_installations_entries():
    """Новый Epic Launcher (v2): %LOCALAPPDATA%\\com.epicgames.eglv2\\installations.jsonl."""
    path = Path(os.environ.get("LOCALAPPDATA", "")) / "com.epicgames.eglv2" / "installations.jsonl"
    if not path.is_file():
        return []
    try:
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return []
    grouped = {}
    for line in lines:
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if not isinstance(obj, dict) or "namespace" not in obj or "itemId" not in obj:
            continue
        ns, item, folder = obj.get("namespace"), obj.get("itemId"), obj.get("dir")
        if not ns or not item or not folder:
            continue
        key = (str(ns).lower(), str(item).lower())
        grouped.setdefault(key, []).append({
            "namespace": str(ns),
            "itemId": str(item),
            "artifactId": str(obj.get("artifactId") or ""),
            "dir": str(folder),
            "complete": bool(obj.get("complete")),
            "launchExecutable": str(obj.get("launchExecutable") or ""),
            "launchCommand": str(obj.get("launchCommand") or "").strip(),
            "version": str(obj.get("version") or ""),
        })
    picked = []
    for infos in grouped.values():
        pick = None
        for info in reversed(infos):
            if info["complete"] and Path(info["dir"]).is_dir():
                pick = info
                break
        if pick is None:
            for info in reversed(infos):
                if info["complete"]:
                    pick = info
                    break
        if pick is None:
            for info in reversed(infos):
                if Path(info["dir"]).is_dir():
                    pick = info
                    break
        if pick is None:
            pick = infos[-1]
        picked.append(pick)
    return picked


def _epic_direct_game_launch(install, launch_exe=None):
    """Ищет exe самой игры внутри установки Epic с собственным лаунчером.

    Например, у Silver Palace в epic\\Game\\Silver Palace Epic\\ лежит
    SilverPalaceClient.exe — он запускает игру напрямую, без нажатия
    «Начать игру» в лаунчере.
    """
    if not install.is_dir():
        return None, []
    game_root = install / "epic" / "Game"
    if not game_root.is_dir():
        return None, []
    candidates = []
    shipping = []
    try:
        top_dirs = [p for p in game_root.iterdir() if p.is_dir()]
    except OSError:
        top_dirs = []
    for d in top_dirs:
        try:
            for p in d.iterdir():
                if not p.is_file() or p.suffix.lower() != ".exe":
                    continue
                low = p.name.lower()
                if low in ("launcher.exe", "unins000.exe", "uninstall.exe", "crashreportclient.exe"):
                    continue
                if "setup" in low or "redist" in low or "crash" in low:
                    continue
                candidates.append(p)
        except OSError:
            pass
        try:
            for p in d.glob("*/Binaries/Win64/*-Win64-Shipping.exe"):
                shipping.append(p.name)
            for p in d.glob("Binaries/Win64/*-Win64-Shipping.exe"):
                shipping.append(p.name)
        except OSError:
            pass
    if not candidates:
        return None, []
    candidates.sort(key=lambda p: (
        0 if "client" in p.name.lower() else 1,
        1 if "launcher" in p.name.lower() else 0,
        len(p.name),
        p.name.lower(),
    ))
    return candidates[0], dedupe(shipping)


def _epic_launcher_process_names(install, launch_exe=None):
    names = []
    if launch_exe is not None:
        names.append(launch_exe.name)
    base = install / "epic" if install else None
    if base is not None and base.is_dir():
        try:
            for d in base.iterdir():
                if not d.is_dir() or d.name.lower() == "game":
                    continue
                try:
                    for p in d.glob("*.exe"):
                        low = p.name.lower()
                        if "launcher" in low or "monitor" in low:
                            names.append(p.name)
                except OSError:
                    continue
        except OSError:
            pass
    return dedupe(names)


def scan_epic():
    games = {}
    shortcut_titles = _epic_shortcut_titles()
    for info in _epic_installations_entries():
        ns, item, art, folder = info["namespace"], info["itemId"], info["artifactId"], info["dir"]
        if not str(info.get("launchExecutable") or "").strip():
            continue
        install = Path(folder)
        title = _epic_display_title(ns, item, art, folder, shortcut_titles)
        if art and not _is_hash_id(art):
            key = f"epic:{art}"
        else:
            key = f"epic:{ns}:{item}"
        exe_rel = info["launchExecutable"].replace("\\", "/").lstrip("/")
        exe_path = install / exe_rel if exe_rel else None
        procs = []
        if exe_rel:
            procs.append(Path(exe_rel).name)
        if str(title).lower() == "fortnite" or art.lower() == "fortnite":
            procs = list(EPIC_KNOWN_PROCESSES["fortnite"]) + procs
        procs = dedupe(procs)
        if art:
            url = f"com.epicgames.launcher://apps/{ns}:{item}:{art}?action=launch"
        else:
            url = f"com.epicgames.launcher://apps/{ns}:{item}?action=launch"
        launch = {"type": "url", "target": url}
        launcher_procs = []
        if exe_path is not None and exe_path.is_file():
            launch["fallback_exe"] = str(exe_path)
        if exe_path is not None and exe_path.name.lower() == "launcher.exe":
            direct_exe, shipping = _epic_direct_game_launch(install, exe_path)
            if direct_exe is not None:
                procs = dedupe([direct_exe.name] + list(shipping))
                launcher_procs = _epic_launcher_process_names(install, exe_path)
                if normalize_text(title) == normalize_text("Silver Palace"):
                    # Прямой запуск SilverPalaceClient.exe живёт ~25 с и выходит:
                    # игре нужен Ticket/EOS-сессия от штатного лаунчера. Поэтому
                    # запускаем через Epic-ссылку и автоматически жмём «Начать игру».
                    launch = {"type": "url", "target": url}
                    if exe_path.is_file():
                        launch["fallback_exe"] = str(exe_path)
                    launch["launcher_exe"] = str(exe_path)
                    launch["game_exe"] = str(direct_exe)
                    launch["auto_confirm"] = {"preset": "silver_palace"}
                else:
                    launch = {
                        "type": "exe",
                        "target": str(direct_exe),
                        "workdir": str(direct_exe.parent),
                        "epic_url": url,
                        "launcher_exe": str(exe_path),
                    }
        entry = {
            "title": title,
            "source": "epic",
            "app_name": art or item,
            "epic_namespace": ns,
            "epic_item_id": item,
            "epic_artifact_id": art,
            "install_dir": str(install) if install.is_dir() else "",
            "launch": launch,
            "processes": procs,
            "aliases": [],
            "installed": install.is_dir(),
        }
        if launcher_procs:
            entry["launcher_processes"] = launcher_procs
        games[key] = entry

    # Старый формат манифестов (для совместимости с другими установками Epic)
    program_data = Path(os.environ.get("PROGRAMDATA", r"C:\ProgramData"))
    manifest_dir = program_data / "Epic" / "EpicGamesLauncher" / "Data" / "Manifests"
    if manifest_dir.is_dir():
        for item_file in manifest_dir.glob("*.item"):
            try:
                data = json.loads(item_file.read_text(encoding="utf-8", errors="replace"))
            except (OSError, ValueError):
                continue
            app = data.get("AppName") or data.get("MainGameAppName")
            if not app or f"epic:{app}" in games:
                continue
            title = data.get("DisplayName") or app
            loc = data.get("InstallLocation") or ""
            exe = data.get("LaunchExecutable") or ""
            ns = data.get("CatalogNamespace") or ""
            catalog = data.get("CatalogItemId") or ""
            procs = dedupe([Path(exe.replace("\\", "/")).name] if exe else [])
            if str(app).lower() == "fortnite":
                procs = dedupe(list(EPIC_KNOWN_PROCESSES["fortnite"]) + procs)
            if ns and catalog:
                url = f"com.epicgames.launcher://apps/{ns}:{app}:{catalog}?action=launch"
            else:
                url = f"com.epicgames.launcher://apps/{app}?action=launch"
            launch = {"type": "url", "target": url}
            if loc and exe:
                exe_full = Path(loc) / exe.replace("\\", "/")
                if exe_full.is_file():
                    launch["fallback_exe"] = str(exe_full)
            games[f"epic:{app}"] = {
                "title": title,
                "source": "epic",
                "app_name": app,
                "install_dir": loc,
                "launch": launch,
                "processes": procs,
                "aliases": [],
                "installed": bool(loc and Path(loc).exists()),
            }
    return games


def find_riot_games_dir():
    for letter in "CDEFGHIJKLMNOPQRSTUVWXYZ":
        d = Path(f"{letter}:\\Riot Games")
        try:
            if (d / "Riot Client" / "RiotClientServices.exe").exists():
                return d
        except OSError:
            continue
    return None


def scan_manual():
    games = {}
    riot = find_riot_games_dir()
    if riot:
        riot_exe = riot / "Riot Client" / "RiotClientServices.exe"
        lol_dir = riot / "League of Legends"
        if (lol_dir / "LeagueClient.exe").exists():
            games["manual:league_of_legends"] = {
                "title": "League of Legends",
                "source": "riot",
                "install_dir": str(lol_dir),
                "launch": {"type": "exe", "target": str(riot_exe),
                           "args": ["--launch-product=league_of_legends", "--launch-patchline=live"],
                           "workdir": str(riot_exe.parent)},
                "processes": [],
                "aliases": [],
                "installed": True,
            }
        val_dir = riot / "VALORANT"
        if (val_dir / "live" / "VALORANT.exe").exists():
            games["manual:valorant"] = {
                "title": "VALORANT",
                "source": "riot",
                "install_dir": str(val_dir),
                "launch": {"type": "exe", "target": str(riot_exe),
                           "args": ["--launch-product=valorant", "--launch-patchline=live"],
                           "workdir": str(riot_exe.parent)},
                "processes": ["VALORANT.exe"],
                "aliases": [],
                "installed": True,
            }

    mc_exe = Path(os.environ.get("APPDATA", "")) / ".minecraft" / "TLauncher.exe"
    if mc_exe.exists():
        games["manual:minecraft"] = {
            "title": "Minecraft (TLauncher)",
            "source": "manual",
            "install_dir": str(mc_exe.parent),
            "launch": {"type": "exe", "target": str(mc_exe)},
            "processes": ["TLauncher.exe"],
            "cmdline_keywords": [".minecraft"],
            "aliases": [],
            "installed": True,
        }

    osu_exe = Path(os.environ.get("LOCALAPPDATA", "")) / "osulazer" / "current" / "osu!.exe"
    if osu_exe.exists():
        games["manual:osu_lazer"] = {
            "title": "osu!(lazer)",
            "source": "manual",
            "install_dir": str(osu_exe.parent),
            "launch": {"type": "exe", "target": str(osu_exe)},
            "processes": ["osu!.exe"],
            "aliases": [],
            "installed": True,
        }

    vime_exe = Path(os.environ.get("USERPROFILE", "")) / "Downloads" / "VimeWorld.exe"
    if vime_exe.exists():
        games["manual:vimeworld"] = {
            "title": "VimeWorld",
            "source": "manual",
            "install_dir": str(vime_exe.parent),
            "launch": {"type": "exe", "target": str(vime_exe)},
            "processes": ["VimeWorld.exe"],
            "aliases": [],
            "installed": True,
        }

    if "epic:Fortnite" not in games:
        games["epic:Fortnite"] = {
            "title": "Fortnite",
            "source": "epic",
            "app_name": "Fortnite",
            "install_dir": "",
            "launch": {"type": "url",
                       "target": "com.epicgames.launcher://apps/Fortnite?action=launch&silent=true"},
            "processes": ["FortniteClient-Win64-Shipping.exe", "FortniteLauncher.exe"],
            "aliases": [],
            "installed": False,
        }
    return games


# ----------------------------------------------------------------------------
# Дополнительные платформы: GOG, EA/Origin, Ubisoft, Battle.net, Rockstar, Xbox
# и просто игры, найденные в папках и реестре Windows
# ----------------------------------------------------------------------------

_SKIP_EXE_RE = re.compile(
    r"(^unins|^uninstall|^setup|^installer|^dxsetup|^dxwebsetup|vcredist|vc_redist|"
    r"redistribut|^redist|crashreport|crashhandler|crashpad|crashsender|unrealcefsubprocess|"
    r"cefsubprocess|notification_helper|createdump|werfault|reportcrash|easyanticheat|"
    r"^be_launcher|start_protected_game|steamerrorreporter|^dotnet|^ndp\d|"
    r"unitycrashhandler|unarc)",
    re.I,
)
_TYPICAL_EXE_SUBDIRS = {
    "binaries", "bin", "bin64", "bin32", "win64", "win32", "x64", "x86", "game", "system",
    "release", "retail", "client", "launcher", "games",
}
_SKIP_EXE_SUBDIRS = {
    "_commonredist", "commonredist", "redist", "redistributable", "redistributables", "directx",
    "vcredist", "support", "installer", "__installer", "uninstall", "uninstaller", "mods", "mod",
    "saved", "save", "saves", "logs", "log", "webcache", "locales", "locale", "localization",
    "crashreportclient", "engine", "plugins", "content", "data", "resources", "config", "cache",
    "docs", "doc", "manual", "tools", "python", "node_modules",
}


def _env_dir(var, *parts):
    base = os.environ.get(var)
    if not base:
        return None
    return Path(base).joinpath(*parts)


def _is_exe_file(path):
    try:
        p = Path(path)
        return p.suffix.lower() == ".exe" and p.is_file()
    except (OSError, TypeError, ValueError):
        return False


def _iter_registry_subkeys(hive, path):
    """Перебирает подключи реестра Windows: (имя, {значение: данные})."""
    try:
        import winreg  # noqa: PLC0415
    except Exception:  # noqa: BLE001
        return
    for view in (0, getattr(winreg, "KEY_WOW64_64KEY", 0), getattr(winreg, "KEY_WOW64_32KEY", 0)):
        try:
            key = winreg.OpenKey(hive, path, 0, winreg.KEY_READ | view)
        except OSError:
            continue
        try:
            count = winreg.QueryInfoKey(key)[0]
            for idx in range(count):
                try:
                    sub_name = winreg.EnumKey(key, idx)
                except OSError:
                    continue
                try:
                    with winreg.OpenKey(key, sub_name) as sub:
                        values = {}
                        for vi in range(winreg.QueryInfoKey(sub)[1]):
                            try:
                                name, value, _typ = winreg.EnumValue(sub, vi)
                                values[str(name)] = value
                            except OSError:
                                continue
                        yield sub_name, values
                except OSError:
                    continue
        finally:
            try:
                winreg.CloseKey(key)
            except Exception:  # noqa: BLE001
                pass


def _reg_get(values, *names):
    lower = {str(k).lower(): v for k, v in (values or {}).items()}
    for name in names:
        if name.lower() in lower:
            value = lower[name.lower()]
            if value not in (None, ""):
                return value
    return None


def _prettify_title(name):
    text = clean_title(str(name or ""))
    if not text:
        return ""
    if " " not in text and re.search(r"[a-zа-я][A-ZА-Я]", text):
        text = re.sub(r"(?<=[a-zа-я])(?=[A-ZА-Я])", " ", text)
        text = re.sub(r"(?<=[A-Za-zА-Яа-я])(?=\d)", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def _pick_main_exe(folder, title_hint=""):
    """Ищет главный .exe игры в папке (корень и типовые подпапки, до 3 уровней)."""
    try:
        folder = Path(folder)
    except (OSError, TypeError, ValueError):
        return None
    if not folder.is_dir():
        return None
    hint = normalize_text(title_hint)
    hint_compact = hint.replace(" ", "")
    hint_tokens = {t for t in hint.split() if len(t) >= 3}
    best = None
    seen_dirs = 0
    queue = [(folder, 0)]
    while queue:
        cur, depth = queue.pop(0)
        seen_dirs += 1
        if seen_dirs > 400:
            break
        try:
            entries = list(os.scandir(cur))
        except OSError:
            continue
        for entry in entries:
            try:
                if entry.is_file(follow_symlinks=False):
                    name = entry.name
                    low = name.lower()
                    if not low.endswith(".exe") or _SKIP_EXE_RE.search(name):
                        continue
                    try:
                        size = entry.stat(follow_symlinks=False).st_size
                    except OSError:
                        size = 0
                    if size < 40 * 1024:
                        continue
                    stem = normalize_text(Path(name).stem)
                    compact = stem.replace(" ", "")
                    score = 0.0
                    if low.endswith("-win64-shipping.exe"):
                        score += 60
                    if hint:
                        if stem and (stem == hint or compact == hint_compact):
                            score += 50
                        elif compact and hint_compact and (compact in hint_compact or hint_compact in compact):
                            score += 35
                        elif hint_tokens and hint_tokens & set(stem.split()):
                            score += 20
                    if low.startswith("play") or stem in ("game", "start", "play"):
                        score += 10
                    if "launcher" in low or "launch" in low or "bootstrap" in low:
                        score -= 15
                    if depth == 0:
                        score += 8
                    score += min(15.0, size / (20.0 * 1024 * 1024))
                    cand = (score, size, -len(name), str(Path(entry.path)))
                    if best is None or cand > best:
                        best = cand
                elif entry.is_dir(follow_symlinks=False) and depth < 3:
                    low = entry.name.lower()
                    if low.startswith(".") or low in _SKIP_EXE_SUBDIRS:
                        continue
                    if depth >= 2 and low not in _TYPICAL_EXE_SUBDIRS:
                        continue
                    queue.append((Path(entry.path), depth + 1))
            except OSError:
                continue
    return Path(best[3]) if best else None


def _make_exe_entry(title, source, exe, install_dir=None, extra=None):
    exe = Path(exe)
    title = str(title or _prettify_title(exe.parent.name) or exe.stem).strip()
    entry = {
        "title": title,
        "source": source,
        "install_dir": str(Path(install_dir) if install_dir else exe.parent),
        "launch": {"type": "exe", "target": str(exe), "workdir": str(exe.parent)},
        "processes": [exe.name],
        "aliases": [],
        "installed": True,
    }
    if extra:
        entry.update(extra)
    return entry


def _drive_subdirs(names):
    out = []
    for root in _iter_drive_roots():
        for name in names:
            cand = root / name
            try:
                if cand.is_dir():
                    out.append(cand)
            except OSError:
                continue
    return out


def _entries_from_platform_dirs(source, containers=(), explicit=()):
    """Собирает игры из папок платформы: containers — папки с подпапками-играми,
    explicit — сами папки игр (или пары (папка, название))."""
    games = {}
    seen = set()

    def add_dir(folder, title_hint=""):
        try:
            folder = Path(folder)
            if not folder.is_dir():
                return
            norm = _norm_path(str(folder))
        except OSError:
            return
        if not norm or norm in seen:
            return
        seen.add(norm)
        title = _prettify_title(title_hint or folder.name)
        if not title:
            return
        exe = _pick_main_exe(folder, title)
        if exe is None:
            return
        base = f"{source}:{normalize_text(title).replace(' ', '_') or normalize_text(str(folder))}"
        key = base
        n = 2
        while key in games:
            key = f"{base}_{n}"
            n += 1
        games[key] = _make_exe_entry(title, source, exe, folder)

    for item in explicit:
        if isinstance(item, (tuple, list)):
            add_dir(item[0], item[1] if len(item) > 1 else "")
        else:
            add_dir(item)
    for root in containers:
        if root is None:
            continue
        try:
            entries = list(os.scandir(Path(root)))
        except OSError:
            continue
        for entry in entries:
            try:
                if not entry.is_dir(follow_symlinks=False):
                    continue
            except OSError:
                continue
            if entry.name.startswith((".", "$")):
                continue
            add_dir(Path(entry.path))
    return games


def _winreg_module():
    try:
        import winreg  # noqa: PLC0415
        return winreg
    except Exception:  # noqa: BLE001
        return None


def scan_gog():
    explicit = []
    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (r"SOFTWARE\WOW6432Node\GOG.com\Games", r"SOFTWARE\GOG.com\Games"):
                for _sub, values in _iter_registry_subkeys(hive, path):
                    loc = _reg_get(values, "path", "InstallLocation", "Install Path")
                    title = _prettify_title(_reg_get(values, "gameName", "DisplayName") or "")
                    if loc:
                        explicit.append((loc, title))
    containers = [
        _env_dir("PROGRAMFILES(X86)", "GOG Galaxy", "Games"),
        _env_dir("PROGRAMFILES", "GOG Galaxy", "Games"),
    ]
    containers += _drive_subdirs(["GOG Games"])
    return _entries_from_platform_dirs("gog", containers=containers, explicit=explicit)


def scan_ea():
    explicit = []
    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (
                r"SOFTWARE\WOW6432Node\EA Games", r"SOFTWARE\EA Games",
                r"SOFTWARE\WOW6432Node\Electronic Arts\EA Games", r"SOFTWARE\Electronic Arts\EA Games",
            ):
                for sub_name, values in _iter_registry_subkeys(hive, path):
                    loc = _reg_get(values, "Install Dir", "InstallDir", "InstallLocation",
                                   "Install Path", "Path")
                    if loc:
                        explicit.append((loc, _prettify_title(sub_name)))
    containers = [
        _env_dir("PROGRAMFILES(X86)", "Origin Games"),
        _env_dir("PROGRAMFILES(X86)", "EA Games"),
        _env_dir("PROGRAMFILES", "EA Games"),
        _env_dir("PROGRAMFILES", "Origin Games"),
    ]
    containers += _drive_subdirs(["Origin Games", "EA Games"])
    return _entries_from_platform_dirs("ea", containers=containers, explicit=explicit)


def scan_ubisoft():
    explicit = []
    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (r"SOFTWARE\WOW6432Node\Ubisoft\Launcher\Installs",
                         r"SOFTWARE\Ubisoft\Launcher\Installs"):
                for _sub, values in _iter_registry_subkeys(hive, path):
                    loc = _reg_get(values, "InstallDir", "Install Dir", "InstallLocation")
                    if loc:
                        explicit.append(loc)
    containers = [
        _env_dir("PROGRAMFILES(X86)", "Ubisoft", "Ubisoft Game Launcher", "games"),
        _env_dir("PROGRAMFILES", "Ubisoft", "Ubisoft Game Launcher", "games"),
    ]
    for root in _drive_subdirs(["Ubisoft Game Launcher"]):
        containers.append(root / "games")
    return _entries_from_platform_dirs("ubisoft", containers=containers, explicit=explicit)


BATTLENET_FOLDER_NAMES = (
    "World of Warcraft", "World of Warcraft _retail_", "Overwatch", "Diablo IV", "Diablo III",
    "Hearthstone", "StarCraft II", "Warcraft III", "Call of Duty", "Heroes of the Storm",
)


def scan_battlenet():
    explicit = []
    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (r"SOFTWARE\WOW6432Node\Blizzard Entertainment",
                         r"SOFTWARE\Blizzard Entertainment"):
                for sub_name, values in _iter_registry_subkeys(hive, path):
                    if sub_name.lower() in ("battle.net", "blizzard error", "blizzard browser"):
                        continue
                    loc = _reg_get(values, "InstallPath", "Install Path", "InstallLocation",
                                   "Install Dir")
                    if loc:
                        explicit.append((loc, _prettify_title(sub_name)))
    for var in ("PROGRAMFILES(X86)", "PROGRAMFILES"):
        base = os.environ.get(var)
        if not base:
            continue
        for name in BATTLENET_FOLDER_NAMES:
            explicit.append((Path(base) / name, name))
    return _entries_from_platform_dirs("battlenet", explicit=explicit)


def scan_rockstar():
    explicit = []
    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (r"SOFTWARE\WOW6432Node\Rockstar Games", r"SOFTWARE\Rockstar Games"):
                for sub_name, values in _iter_registry_subkeys(hive, path):
                    loc = _reg_get(values, "InstallFolder", "InstallLocation",
                                   "Install Folder", "Install Dir")
                    if loc:
                        explicit.append((loc, _prettify_title(sub_name)))
    containers = [
        _env_dir("PROGRAMFILES", "Rockstar Games"),
        _env_dir("PROGRAMFILES(X86)", "Rockstar Games"),
    ]
    containers += _drive_subdirs(["Rockstar Games"])
    return _entries_from_platform_dirs("rockstar", containers=containers, explicit=explicit)


def scan_xbox():
    explicit = []
    for drive in _iter_drive_roots():
        xbox = drive / "XboxGames"
        try:
            if not xbox.is_dir():
                continue
            children = [Path(e.path) for e in os.scandir(xbox) if e.is_dir(follow_symlinks=False)]
        except OSError:
            continue
        for child in children:
            content = child / "Content"
            explicit.append((content if content.is_dir() else child, _prettify_title(child.name)))
    return _entries_from_platform_dirs("xbox", explicit=explicit[:200])


_STANDALONE_SKIP_NAMES = {
    "windows", "$recycle.bin", "system volume information", "recovery", "perflogs", "programdata",
    "msocache", "documents and settings", "config.msi", "users", "program files", "program files (x86)",
    "steam", "steamlibrary", "steamapps", "steamlibrary2", "epic", "epic games", "epicgameslauncher",
    "riot games", "valorant", "telegram desktop", "resources", "temp", "tmp", "backups",
    "xboxgames", "gog games", "gog galaxy", "ea games", "ea desktop", "origin games",
    "ubisoft", "ubisoft game launcher", "ubisoft connect", "rockstar games", "battle.net",
    "blizzard", "hoyoplay", "nvidia", "amd", "intel", "microsoft", "microsoft edge",
    "google", "chrome", "mozilla", "firefox", "opera", "yandex", "common files",
    "internet explorer", "msys64", "mingw64", "cygwin", "windowsapps", "teamspeak", "team speak",
    "porthole", "steamvr", "wallpaper engine", "python", "nodejs", "git", "7-zip", "winrar",
    "anydesk", "teamviewer", "discord", "zoom", "skype", "office", "libreoffice", "vlc",
}
_GAME_LIBRARY_DIR_NAMES = {"games", "игры", "game", "gamelibrary", "game library", "my games", "мои игры"}
_VERSION_LIKE_RE = re.compile(r"^\d+(?:\.\d+)+$")


def _safe_size(entry):
    try:
        return entry.stat(follow_symlinks=False).st_size
    except OSError:
        return 0


def _folder_game_markers(folder):
    """Признаки того, что папка — игра (Unity, Unreal, Steam API, большие .pak и т. п.)."""
    try:
        folder = Path(folder)
        entries = list(os.scandir(folder))
    except OSError:
        return False
    names = {e.name.lower() for e in entries}
    for marker in ("unityplayer.dll", "gameassembly.dll", "steam_api64.dll", "steam_api.dll",
                   "steam_appid.txt", "steam_emu.ini", "easyanticheat_setup.exe", "battleye"):
        if marker in names:
            return True
    for entry in entries:
        low = entry.name.lower()
        try:
            is_dir = entry.is_dir(follow_symlinks=False)
        except OSError:
            continue
        if is_dir:
            if low == "binaries":
                try:
                    for sub in os.scandir(entry.path):
                        sub_low = sub.name.lower()
                        if not sub_low.startswith("win") and sub_low not in ("x64", "x86"):
                            continue
                        for exe in os.scandir(sub.path):
                            if exe.name.lower().endswith(".exe") and not _SKIP_EXE_RE.search(exe.name):
                                return True
                except OSError:
                    pass
            if low.endswith("_data"):
                try:
                    for sub in os.scandir(entry.path):
                        if sub.name.lower() in ("managed", "resources.assets", "globalgamemanagers"):
                            return True
                except OSError:
                    pass
        else:
            if low.endswith(".exe") and (low.endswith("-win64-shipping.exe") or low in ("ue4prereqsetup_x64.exe",)):
                return True
            if low.endswith((".pak", ".ucas", ".utoc", ".vpk")) and _safe_size(entry) > 200 * 1024 * 1024:
                return True
    return False


def _standalone_candidates():
    out = []
    seen = set()

    def add(path):
        try:
            folder = Path(path)
            if not folder.is_dir():
                return
            low = folder.name.strip().lower()
            if low in _STANDALONE_SKIP_NAMES or _VERSION_LIKE_RE.match(low):
                return
            norm = _norm_path(str(folder))
        except OSError:
            return
        if norm and norm not in seen:
            seen.add(norm)
            out.append(folder)

    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (
                r"SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall",
                r"SOFTWARE\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall",
            ):
                for _sub, values in _iter_registry_subkeys(hive, path):
                    loc = _reg_get(values, "InstallLocation", "Install Dir", "InstallFolder")
                    if loc:
                        add(loc)
                    icon = _reg_get(values, "DisplayIcon")
                    if icon:
                        icon_path = Path(str(icon).split(",")[0].strip().strip('"'))
                        if icon_path.suffix.lower() == ".exe" and _is_exe_file(icon_path):
                            add(icon_path.parent)
    for drive in _iter_drive_roots():
        try:
            entries = list(os.scandir(drive))
        except OSError:
            continue
        for entry in entries:
            try:
                if not entry.is_dir(follow_symlinks=False):
                    continue
            except OSError:
                continue
            low = entry.name.lower()
            if low.startswith((".", "$")):
                continue
            if low in _GAME_LIBRARY_DIR_NAMES:
                try:
                    for sub in os.scandir(entry.path):
                        try:
                            if sub.is_dir(follow_symlinks=False):
                                add(sub.path)
                        except OSError:
                            continue
                except OSError:
                    pass
                continue
            if low in _STANDALONE_SKIP_NAMES:
                continue
            add(entry.path)
    user_games = _env_dir("USERPROFILE", "Games")
    if user_games is not None and user_games.is_dir():
        try:
            for sub in os.scandir(user_games):
                if sub.is_dir(follow_symlinks=False):
                    add(sub.path)
        except OSError:
            pass
    for var in ("PROGRAMFILES", "PROGRAMFILES(X86)"):
        base = os.environ.get(var)
        if not base:
            continue
        try:
            for entry in os.scandir(base):
                if entry.is_dir(follow_symlinks=False):
                    add(entry.path)
        except OSError:
            continue
    try:
        local_programs = _env_dir("LOCALAPPDATA", "Programs")
        if local_programs is not None and local_programs.is_dir():
            for entry in os.scandir(local_programs):
                if entry.is_dir(follow_symlinks=False):
                    add(entry.path)
    except OSError:
        pass
    return out


def scan_other_games():
    """Просто игры: папки на дисках, в «Games», Program Files и записи реестра Windows."""
    games = {}
    seen_titles = set()
    for folder in _standalone_candidates():
        try:
            if not _folder_game_markers(folder):
                continue
        except OSError:
            continue
        exe = _pick_main_exe(folder, folder.name)
        if exe is None:
            continue
        title = _prettify_title(folder.name) or _prettify_title(exe.stem)
        if not title:
            continue
        title_key = normalize_text(title).replace(" ", "")
        if not title_key or title_key in seen_titles:
            continue
        seen_titles.add(title_key)
        key = f"other:{normalize_text(title).replace(' ', '_')}"
        n = 2
        base = key
        while key in games:
            key = f"{base}_{n}"
            n += 1
        games[key] = _make_exe_entry(title, "other", exe, folder)
    return games


# ----------------------------------------------------------------------------
# Музыкальные программы: Яндекс Музыка, Spotify, VK Музыка, AIMP и др.
# ----------------------------------------------------------------------------

_MUSIC_FOLDER_HINTS = ("yandex", "яндекс", "spotify", "vk", "вк", "music", "музык",
                       "aimp", "foobar", "winamp", "itunes", "musicbee", "deezer", "tidal", "apple")


def _music_def_for_text(text):
    low = str(text or "").lower()
    for defn in MUSIC_APP_DEFS:
        rx = defn.get("display_re")
        if rx is not None and rx.search(low):
            return defn
    return None


def _find_exe_named(root, exe_names, max_depth=2):
    names = {str(n).lower() for n in (exe_names or []) if n}
    if not names:
        return None
    try:
        root = Path(root)
        if not root.is_dir():
            return None
    except OSError:
        return None
    queue = [(root, 0)]
    seen = 0
    while queue:
        cur, depth = queue.pop(0)
        seen += 1
        if seen > 300:
            break
        try:
            entries = list(os.scandir(cur))
        except OSError:
            continue
        for entry in entries:
            try:
                if entry.is_file(follow_symlinks=False):
                    if entry.name.lower() in names:
                        return Path(entry.path)
                elif entry.is_dir(follow_symlinks=False) and depth < max_depth:
                    low = entry.name.lower()
                    if low.startswith(".") or low in ("locales", "resources", "logs", "cache", "data"):
                        continue
                    queue.append((Path(entry.path), depth + 1))
            except OSError:
                continue
    return None


def scan_music_apps():
    """Ищет установленные музыкальные программы (Яндекс Музыка, Spotify, AIMP и др.)."""
    found = {}

    def add(defn, exe):
        if defn is None or defn["key"] in found:
            return
        try:
            path = Path(str(exe or "").strip().strip('"'))
            if not _is_exe_file(path):
                return
            found[defn["key"]] = (defn, path)
        except OSError:
            return

    winreg = _winreg_module()
    if winreg is not None:
        for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for path in (r"SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall",
                         r"SOFTWARE\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall"):
                for _sub, values in _iter_registry_subkeys(hive, path):
                    defn = _music_def_for_text(str(_reg_get(values, "DisplayName") or ""))
                    if defn is None or defn["key"] in found:
                        continue
                    candidate = None
                    icon = str(_reg_get(values, "DisplayIcon") or "")
                    if icon:
                        icon_exe = Path(icon.split(",")[0].strip().strip('"'))
                        if _is_exe_file(icon_exe):
                            candidate = icon_exe
                    if candidate is None:
                        loc = str(_reg_get(values, "InstallLocation") or "").strip().strip('"')
                        if loc:
                            candidate = _find_exe_named(loc, defn.get("exe_names") or [], max_depth=2)
                    if candidate is None:
                        un = str(_reg_get(values, "UninstallString") or "")
                        match = re.search(r'([A-Za-z]:\\[^"]+?\.exe)', un)
                        if match:
                            candidate = _find_exe_named(
                                Path(match.group(1)).parent, defn.get("exe_names") or [], max_depth=2,
                            )
                    add(defn, candidate)

    if psutil is not None:
        try:
            proc_names = {}
            for proc in psutil.process_iter(["name", "exe"]):
                info = proc.info or {}
                name = str(info.get("name") or "").lower()
                exe = info.get("exe")
                if name and exe:
                    proc_names.setdefault(name, exe)
            for defn in MUSIC_APP_DEFS:
                if defn["key"] in found:
                    continue
                for exe_name in defn.get("exe_names") or []:
                    exe = proc_names.get(str(exe_name).lower())
                    if exe:
                        add(defn, exe)
                        break
        except Exception:  # noqa: BLE001
            pass

    bases = []
    for var, extra in (("LOCALAPPDATA", ("Programs",)), ("LOCALAPPDATA", ()),
                       ("APPDATA", ()), ("PROGRAMFILES", ()), ("PROGRAMFILES(X86)", ())):
        base = _env_dir(var, *extra) if extra else _env_dir(var)
        if base is not None:
            bases.append(base)
    for defn in MUSIC_APP_DEFS:
        if defn["key"] in found:
            continue
        names = defn.get("exe_names") or []
        candidate = None
        for base in bases:
            for dirname in defn.get("dir_names") or []:
                candidate = _find_exe_named(base / dirname, names, max_depth=2)
                if candidate:
                    break
            if candidate:
                break
        if candidate is None:
            for base in bases:
                try:
                    children = list(os.scandir(base))
                except OSError:
                    continue
                for entry in children:
                    try:
                        if not entry.is_dir(follow_symlinks=False):
                            continue
                    except OSError:
                        continue
                    low = entry.name.lower()
                    if not any(hint in low for hint in _MUSIC_FOLDER_HINTS):
                        continue
                    candidate = _find_exe_named(Path(entry.path), names, max_depth=2)
                    if candidate:
                        break
                if candidate:
                    break
        add(defn, candidate)

    games = {}
    for defn in MUSIC_APP_DEFS:
        item = found.get(defn["key"])
        if item is None:
            continue
        defn, exe = item
        exe = Path(exe).resolve()
        games[defn["key"]] = {
            "title": defn["title"],
            "source": "music",
            "install_dir": str(exe.parent),
            "launch": {
                "type": "exe",
                "target": str(exe),
                "workdir": str(exe.parent),
                "after_launch": "music_play",
                "smtc_match": defn.get("smtc_match") or "",
            },
            "processes": [exe.name],
            "aliases": list(defn.get("aliases") or []),
            "installed": True,
        }
    return games


def _music_smtc_action(match, action="play", wait=0.0):
    """Управление воспроизведением через медиасессии Windows (SMTC, помощник media_control.ps1)."""
    helper = BASE_DIR / "media_control.ps1"
    if not IS_WINDOWS or not helper.is_file():
        return "NO_HELPER"
    try:
        res = subprocess.run(
            ["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass",
             "-WindowStyle", "Hidden", "-File", str(helper),
             "-Action", str(action), "-Match", str(match or ""), "-Wait", str(float(wait or 0.0))],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=20, creationflags=CREATE_NO_WINDOW, stdin=subprocess.DEVNULL,
        )
    except Exception as exc:  # noqa: BLE001
        log(f"Музыка: ошибка медиа-помощника: {exc}")
        return "ERROR"
    lines = [ln.strip() for ln in (res.stdout or "").splitlines() if ln.strip()]
    return lines[-1] if lines else f"ERROR rc={res.returncode}"


def _music_process_pids(game):
    names = {str(n).lower() for n in (game.get("processes") or []) if n}
    exe_name = Path(str((game.get("launch") or {}).get("target") or "")).name.lower()
    if exe_name:
        names.add(exe_name)
    pids = set()
    if psutil is not None and names:
        try:
            for proc in psutil.process_iter(["pid", "name"]):
                info = proc.info or {}
                if str(info.get("name") or "").lower() in names:
                    pids.add(int(info["pid"]))
        except Exception:  # noqa: BLE001
            pass
    return pids


def _find_music_window(game):
    """Возвращает (главное_окно, окно_рендера Chromium) музыкального приложения."""
    if not IS_WINDOWS:
        return None, None
    pids = _music_process_pids(game)
    if not pids:
        return None, None
    from ctypes import wintypes  # noqa: PLC0415
    user32 = ctypes.windll.user32
    EnumProc = ctypes.WINFUNCTYPE(ctypes.c_bool, wintypes.HWND, wintypes.LPARAM)
    candidates = []

    def top_cb(hwnd, _lparam):
        try:
            if not user32.IsWindowVisible(hwnd):
                return True
            pid = wintypes.DWORD()
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            if int(pid.value) not in pids:
                return True
            rect = wintypes.RECT()
            if not user32.GetWindowRect(hwnd, ctypes.byref(rect)):
                return True
            width = rect.right - rect.left
            height = rect.bottom - rect.top
            if width < 250 or height < 180:
                return True
            title_buf = ctypes.create_unicode_buffer(256)
            user32.GetWindowTextW(hwnd, title_buf, 256)
            cls_buf = ctypes.create_unicode_buffer(256)
            user32.GetClassNameW(hwnd, cls_buf, 256)
            candidates.append((
                cls_buf.value.startswith("Chrome_WidgetWin"), bool(title_buf.value.strip()),
                width * height, hwnd,
            ))
        except Exception:  # noqa: BLE001
            pass
        return True

    try:
        user32.EnumWindows(EnumProc(top_cb), 0)
    except Exception:  # noqa: BLE001
        return None, None
    if not candidates:
        return None, None
    candidates.sort(reverse=True)
    main_hwnd = candidates[0][3]
    children = []

    def child_cb(hwnd, _lparam):
        try:
            cls_buf = ctypes.create_unicode_buffer(256)
            user32.GetClassNameW(hwnd, cls_buf, 256)
            if cls_buf.value == "Chrome_RenderWidgetHostHWND":
                rect = wintypes.RECT()
                user32.GetWindowRect(hwnd, ctypes.byref(rect))
                children.append(((rect.right - rect.left) * (rect.bottom - rect.top), hwnd))
        except Exception:  # noqa: BLE001
            pass
        return True

    try:
        user32.EnumChildWindows(main_hwnd, EnumProc(child_cb), 0)
    except Exception:  # noqa: BLE001
        pass
    render_hwnd = None
    if children:
        children.sort(reverse=True)
        render_hwnd = children[0][1]
    return main_hwnd, render_hwnd


def _post_space_to_hwnd(hwnd):
    """Отправляет пробел окну Chromium без перехвата фокуса (Play/Pause в Яндекс Музыке и др.)."""
    if not hwnd:
        return False
    try:
        user32 = ctypes.windll.user32
        WM_KEYDOWN, WM_CHAR, WM_KEYUP, VK_SPACE = 0x0100, 0x0102, 0x0101, 0x20
        scan = 0x39
        down = 1 | (scan << 16)
        up = 1 | (scan << 16) | (1 << 30) | (1 << 31)
        user32.PostMessageW(hwnd, WM_KEYDOWN, VK_SPACE, down)
        time.sleep(0.05)
        user32.PostMessageW(hwnd, WM_CHAR, VK_SPACE, down)
        time.sleep(0.05)
        user32.PostMessageW(hwnd, WM_KEYUP, VK_SPACE, up)
        return True
    except Exception:  # noqa: BLE001
        return False


def _send_media_play_key():
    if not IS_WINDOWS:
        return
    try:
        user32 = ctypes.windll.user32
        user32.keybd_event(0xB3, 0, 0, 0)
        time.sleep(0.05)
        user32.keybd_event(0xB3, 0, 2, 0)
    except Exception:  # noqa: BLE001
        pass


def _capture_window_bgra(hwnd):
    """Снимок окна через PrintWindow (работает, даже если окно перекрыто другими)."""
    if not IS_WINDOWS or not hwnd:
        return None
    from ctypes import wintypes  # noqa: PLC0415
    user32 = ctypes.windll.user32
    gdi32 = ctypes.windll.gdi32
    rect = wintypes.RECT()
    if not user32.GetWindowRect(hwnd, ctypes.byref(rect)):
        return None
    width = rect.right - rect.left
    height = rect.bottom - rect.top
    if width <= 0 or height <= 0 or width > 6000 or height > 4000:
        return None
    hdc_win = None
    hdc_mem = None
    hbmp = None
    try:
        hdc_win = user32.GetWindowDC(hwnd)
        if not hdc_win:
            return None
        hdc_mem = gdi32.CreateCompatibleDC(hdc_win)
        hbmp = gdi32.CreateCompatibleBitmap(hdc_win, width, height)
        if not hdc_mem or not hbmp:
            return None
        old = gdi32.SelectObject(hdc_mem, hbmp)
        try:
            ok = user32.PrintWindow(hwnd, hdc_mem, 2)
        except Exception:  # noqa: BLE001
            ok = 0
        if not ok:
            return None
        class _BITMAPINFOHEADER(ctypes.Structure):
            _fields_ = [
                ("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG),
                ("biHeight", wintypes.LONG), ("biPlanes", wintypes.WORD),
                ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
                ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG),
                ("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD),
                ("biClrImportant", wintypes.DWORD),
            ]
        bmi = _BITMAPINFOHEADER()
        bmi.biSize = ctypes.sizeof(_BITMAPINFOHEADER)
        bmi.biWidth = width
        bmi.biHeight = -height
        bmi.biPlanes = 1
        bmi.biBitCount = 32
        bmi.biCompression = 0
        buf = ctypes.create_string_buffer(width * height * 4)
        gdi32.SelectObject(hdc_mem, old)
        lines = gdi32.GetDIBits(hdc_mem, hbmp, 0, height, buf, ctypes.byref(bmi), 0)
        if not lines:
            return None
        return bytes(buf.raw), width, height
    except Exception:  # noqa: BLE001
        return None
    finally:
        try:
            if hdc_mem:
                gdi32.DeleteDC(hdc_mem)
            if hbmp:
                gdi32.DeleteObject(hbmp)
            if hdc_win:
                user32.ReleaseDC(hwnd, hdc_win)
        except Exception:  # noqa: BLE001
            pass


def _find_yellow_play_button(hwnd):
    """Ищет жёлтую круглую кнопку Play в нижней части окна Яндекс Музыки (PrintWindow)."""
    cap = _capture_window_bgra(hwnd)
    if not cap:
        return None
    buf, width, height = cap
    y_start = int(height * 0.70)
    y_end = int(height * 0.97)
    pts = []
    step = 2
    for y in range(y_start, y_end, step):
        row = y * width * 4
        for x in range(0, width, step):
            i = row + x * 4
            b = buf[i]
            g = buf[i + 1]
            r = buf[i + 2]
            if r >= 210 and g >= 170 and b <= 120 and r - b >= 110:
                pts.append((x, y))
    if len(pts) < 200:
        return None
    y_bins = Counter((y // 6) * 6 for _x, y in pts)
    y0 = y_bins.most_common(1)[0][0] + 3
    band = [(x, y) for x, y in pts if abs(y - y0) <= 36]
    if len(band) < 150:
        return None
    xs = sorted(x for x, _ in band)
    x_med = xs[len(xs) // 2]
    cluster = [(x, y) for x, y in band if abs(x - x_med) <= 48]
    if len(cluster) < 150:
        return None
    cx = int(round(sum(x for x, _ in cluster) / len(cluster)))
    cy = int(round(sum(y for _, y in cluster) / len(cluster)))
    return cx, cy


def _post_mouse_click(hwnd, x, y):
    """Клик мышью окну Chromium без перехвата фокуса (работает для Яндекс Музыки)."""
    if not hwnd:
        return False
    try:
        user32 = ctypes.windll.user32
        WM_MOUSEMOVE, WM_LBUTTONDOWN, WM_LBUTTONUP = 0x0200, 0x0201, 0x0202
        lp = ((int(y) & 0xFFFF) << 16) | (int(x) & 0xFFFF)
        user32.PostMessageW(hwnd, WM_MOUSEMOVE, 0, lp)
        time.sleep(0.05)
        user32.PostMessageW(hwnd, WM_LBUTTONDOWN, 1, lp)
        time.sleep(0.08)
        user32.PostMessageW(hwnd, WM_LBUTTONUP, 0, lp)
        return True
    except Exception:  # noqa: BLE001
        return False


def _music_play_worker(game, already_running=False):
    title = game.get("title", "?")
    launch = game.get("launch") or {}
    match = str(launch.get("smtc_match") or "")
    helper_ready = IS_WINDOWS and (BASE_DIR / "media_control.ps1").is_file()
    deadline = time.time() + (36.0 if not already_running else 22.0)
    main_hwnd = None
    render_hwnd = None
    window_seen_at = 0.0
    click_tries = 0
    space_tries = 0
    key_sent = False
    try:
        while time.time() < deadline:
            res = _music_smtc_action(match, "play", 0.0) if helper_ready else "NO_HELPER"
            if res in ("PLAYING", "STARTED"):
                log(f"Музыка: {title} — воспроизведение запущено" + (" (уже играла)" if res == "PLAYING" else ""))
                return True
            if res.startswith("TRIED"):
                time.sleep(1.0)
                continue
            if render_hwnd is None or main_hwnd is None:
                main, render = _find_music_window(game)
                if main is not None:
                    main_hwnd = main
                    if window_seen_at == 0.0:
                        window_seen_at = time.time()
                        if not already_running:
                            time.sleep(1.0)
                    if render is not None and render_hwnd is None:
                        render_hwnd = render
                if render_hwnd is None:
                    if main_hwnd is not None and time.time() - window_seen_at >= (2.5 if not already_running else 0.5):
                        if not key_sent:
                            key_sent = True
                            _send_media_play_key()
                            log(f"Музыка: {title} — отправляю медиа-клавишу Play")
                            time.sleep(2.0)
                            continue
                    time.sleep(0.5)
                    continue
            if click_tries < 4:
                coords = _find_yellow_play_button(main_hwnd)
                if coords is not None:
                    click_tries += 1
                    _post_mouse_click(render_hwnd, coords[0], coords[1])
                    log(f"Музыка: {title} — нажимаю Play ({coords[0]}, {coords[1]})")
                    time.sleep(2.0)
                    continue
            if window_seen_at and time.time() - window_seen_at >= 6.0 and space_tries < 3:
                space_tries += 1
                _post_space_to_hwnd(render_hwnd)
                log(f"Музыка: {title} — пробую пробел (попытка {space_tries})")
                time.sleep(2.0)
                continue
            if space_tries >= 3 and click_tries >= 4 and not key_sent:
                key_sent = True
                _send_media_play_key()
                time.sleep(2.0)
                continue
            time.sleep(0.8)
    except Exception as exc:  # noqa: BLE001
        log(f"Музыка: ошибка автозапуска {title}: {exc}")
    log(f"Музыка: {title} — не удалось автоматически начать воспроизведение")
    return False


def _schedule_music_play(game, already_running=False):
    launch = game.get("launch") or {}
    if (str(game.get("source") or "") != "music"
            and str(launch.get("after_launch") or "").lower() != "music_play"):
        return
    threading.Thread(
        target=_music_play_worker, args=(game, already_running), name="music-play", daemon=True,
    ).start()


# ----------------------------------------------------------------------------
# Гача-игры со своими лаунчерами (HoYoPlay, Wuthering Waves и др.)
# ----------------------------------------------------------------------------

GACHA_DEFS = [
    {
        "key": "manual:genshin_impact",
        "title": "Genshin Impact",
        "source": "hoyoplay",
        "game_id": "hk4e_global",
        "dir_re": [r"^genshin\s*impact(\s*game)?$", r"^genshinimpact(\s*game)?$"],
        "exe_names": ["GenshinImpact.exe"],
        "aliases": ["геншин", "геншин импакт", "геншин инпакт", "геншин импак", "genshin",
                    "genshin impact", "геншин геншин"],
        "categories": ["гачи", "РПГ", "сюжетные", "экшены"],
    },
    {
        "key": "manual:honkai_star_rail",
        "title": "Honkai: Star Rail",
        "source": "hoyoplay",
        "game_id": "hkrpg_global",
        "dir_re": [r"^(honkai[\s:]*)?star[\s_]*rail(\s*game)?$", r"^honkaistarrail(\s*game)?$"],
        "exe_names": ["StarRail.exe"],
        "aliases": ["хонкай стар рейл", "хонкай стар раил", "хонкай стар", "стар рейл",
                    "стар раил", "хонкай", "honkai star rail", "star rail", "хср"],
        "categories": ["гачи", "РПГ", "сюжетные"],
    },
    {
        "key": "manual:zenless_zone_zero",
        "title": "Zenless Zone Zero",
        "source": "hoyoplay",
        "game_id": "nap_global",
        "dir_re": [r"^zenless\s*zone\s*zero(\s*game)?$", r"^zenlesszonezero(\s*game)?$"],
        "exe_names": ["ZenlessZoneZero.exe"],
        "aliases": ["зенлес зон зиро", "зенлес зон зеро", "зенлесс зон зиро", "зенлес",
                    "ззз", "zenless zone zero", "zenless", "зенлес зона зеро"],
        "categories": ["гачи", "экшены", "РПГ"],
    },
    {
        "key": "manual:wuthering_waves",
        "title": "Wuthering Waves",
        "source": "kuro",
        "dir_re": [r"^wuthering\s*waves(\s*game)?$", r"^wutheringwaves(\s*game)?$"],
        "exe_names": ["Wuthering Waves.exe", "Client-Win64-Shipping.exe"],
        "aliases": ["вутеринг вейвс", "вутер вейвс", "вутер вейв", "вутер", "вува",
                    "wuthering waves", "wuwa", "вутеринг"],
        "categories": ["гачи", "экшены", "РПГ", "сюжетные"],
    },
    {
        "key": "manual:honkai_impact_3rd",
        "title": "Honkai Impact 3rd",
        "source": "hoyoplay",
        "game_id": "bh3_global",
        "dir_re": [r"^honkai\s*impact\s*3", r"^honkaiimpact3"],
        "exe_names": ["BH3.exe", "HonkaiImpact3.exe"],
        "aliases": ["хонкай импакт", "хонкай импакт 3", "хонкай импакт три", "honkai impact 3rd"],
        "categories": ["гачи", "экшены", "РПГ"],
    },
]


def _find_hoyoplay_dir():
    candidates = []
    for var in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA"):
        base = os.environ.get(var)
        if base:
            candidates.append(Path(base) / "HoYoPlay")
    try:
        import winreg  # noqa: PLC0415
        for root in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
            for view in (0, getattr(winreg, "KEY_WOW64_64KEY", 0), getattr(winreg, "KEY_WOW64_32KEY", 0)):
                try:
                    with winreg.OpenKey(
                        root, r"SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall", 0,
                        winreg.KEY_READ | view,
                    ) as key:
                        for idx in range(winreg.QueryInfoKey(key)[0]):
                            try:
                                sub = winreg.EnumKey(key, idx)
                                with winreg.OpenKey(key, sub) as item:
                                    try:
                                        name = winreg.QueryValueEx(item, "DisplayName")[0]
                                    except OSError:
                                        continue
                                    if str(name).strip().lower() == "hoyoplay":
                                        try:
                                            loc = winreg.QueryValueEx(item, "InstallLocation")[0]
                                            if loc:
                                                candidates.append(Path(loc))
                                        except OSError:
                                            pass
                            except OSError:
                                continue
                except OSError:
                    continue
    except Exception:  # noqa: BLE001
        pass
    for cand in candidates:
        try:
            if (cand / "launcher.exe").is_file() or (cand / "games").is_dir():
                return cand
        except OSError:
            continue
    return None


def _hoyoplay_gamedata_paths():
    path = (Path(os.environ.get("APPDATA", "")) / "Cognosphere" / "HYP" / "1_0" / "data" / "gamedata.dat")
    if not path.is_file():
        return []
    try:
        raw = path.read_bytes().decode("utf-8", errors="ignore")
    except OSError:
        return []
    out = []
    for field in ("installPath", "persistentInstallPath"):
        for m in re.finditer(r'"%s"\s*:\s*"((?:[^"\\]|\\.)*)"' % field, raw):
            value = m.group(1)
            try:
                value = json.loads(f'"{value}"')
            except ValueError:
                value = value.replace("\\\\", "\\")
            value = str(value or "").strip()
            if value and value not in out:
                out.append(value)
    return out


def _iter_drive_roots():
    for letter in "CDEFGHIJKLMNOPQRSTUVWXYZ":
        root = Path(f"{letter}:\\")
        try:
            if root.exists():
                yield root
        except OSError:
            continue


def _gacha_matching_dirs(defs):
    """Ищет папки игр в корнях дисков (глубина 2), в HoYoPlay и в gamedata.dat."""
    matched = []
    seen = set()

    def add(path):
        try:
            p = Path(path)
            if not p.is_dir():
                return
            key = _norm_path(str(p))
            if key in seen:
                return
            seen.add(key)
            matched.append(p)
        except OSError:
            return

    hoyo_dir = _find_hoyoplay_dir()
    roots = []
    if hoyo_dir is not None:
        roots.append(hoyo_dir / "games")
        roots.append(hoyo_dir)
        for p in (hoyo_dir / "games").glob("*"):
            add(p)
    for p in _hoyoplay_gamedata_paths():
        add(p)
    roots += list(_iter_drive_roots())
    skip_root_names = {
        "windows", "$recycle.bin", "system volume information", "recovery", "perflogs",
        "programdata", "msocache", "documents and settings", "config.msi",
    }
    for root in roots:
        if not root.is_dir():
            continue
        try:
            entries = list(os.scandir(root))
        except OSError:
            continue
        for entry in entries:
            try:
                if not entry.is_dir(follow_symlinks=False):
                    continue
            except OSError:
                continue
            name_l = entry.name.lower()
            if name_l.startswith("$") or name_l in skip_root_names:
                continue
            for d in defs:
                if any(re.search(rx, entry.name, re.I) for rx in d["dir_re"]):
                    add(entry.path)
            try:
                for sub in os.scandir(entry.path):
                    try:
                        if not sub.is_dir(follow_symlinks=False):
                            continue
                    except OSError:
                        continue
                    for d in defs:
                        if any(re.search(rx, sub.name, re.I) for rx in d["dir_re"]):
                            add(sub.path)
            except OSError:
                continue
    return matched


def _find_exe_near(root, exe_names, max_depth=2):
    try:
        root = Path(root)
    except OSError:
        return None
    queue = [(root, 0)]
    while queue:
        cur, depth = queue.pop(0)
        for name in exe_names:
            cand = cur / name
            try:
                if cand.is_file():
                    return cand
            except OSError:
                continue
        if depth >= max_depth:
            continue
        try:
            children = list(os.scandir(cur))
        except OSError:
            continue
        for entry in children:
            try:
                if not entry.is_dir(follow_symlinks=False):
                    continue
            except OSError:
                continue
            if entry.name.lower() in ("saved", "logs", "log", "data", "engine", "plugins",
                                      "crashreportclient", "installer", "webcache", "google"):
                continue
            queue.append((Path(entry.path), depth + 1))
    return None


def scan_gacha():
    games = {}
    matched_dirs = _gacha_matching_dirs(GACHA_DEFS)
    hoyo_dir = _find_hoyoplay_dir()
    for d in GACHA_DEFS:
        dirs = [p for p in matched_dirs
                if any(re.search(rx, p.name, re.I) for rx in d["dir_re"])]
        exe = None
        for folder in dirs:
            exe = _find_exe_near(folder, d["exe_names"])
            if exe is not None:
                break
        if exe is None:
            continue
        procs = [exe.name]
        if d["title"] == "Wuthering Waves":
            procs.append("Wuthering Waves.exe")
        procs = dedupe(procs)
        entry = {
            "title": d["title"],
            "source": d["source"],
            "install_dir": str(exe.parent),
            "launch": {"type": "exe", "target": str(exe), "workdir": str(exe.parent)},
            "processes": procs,
            "aliases": list(d["aliases"]),
            "categories": normalize_category_list(d["categories"]),
            "installed": True,
        }
        if hoyo_dir is not None and (hoyo_dir / "launcher.exe").is_file() and d["source"] == "hoyoplay":
            entry["launcher"] = {"name": "HoYoPlay", "exe": str(hoyo_dir / "launcher.exe"),
                                 "game_id": d.get("game_id", "")}
        games[d["key"]] = entry
    return games


SOURCE_LABELS_RU = {
    "steam": "Steam",
    "epic": "Epic Games",
    "gog": "GOG",
    "ea": "EA / Origin",
    "ubisoft": "Ubisoft Connect",
    "battlenet": "Battle.net",
    "rockstar": "Rockstar Games",
    "xbox": "Xbox / Microsoft Store",
    "riot": "Riot Games",
    "hoyoplay": "HoYoPlay",
    "kuro": "Kuro Games",
    "manual": "Вручную",
    "other": "Другие игры",
    "music": "Музыка",
}

PLATFORM_SCANNERS = (
    scan_steam, scan_epic, scan_gog, scan_ea, scan_ubisoft, scan_battlenet,
    scan_rockstar, scan_xbox, scan_music_apps, scan_manual, scan_gacha,
)


def _compact_title_key(title):
    return normalize_text(title).replace(" ", "")


def discover_all_with_report():
    """Полная автопроверка: все платформы + просто игры в папках/реестре.

    Возвращает (games, report), где report — список словарей
    {"source", "label", "found", "installed"} по источникам.
    """
    games = {}
    for scanner in PLATFORM_SCANNERS:
        try:
            found = scanner()
        except Exception as exc:  # noqa: BLE001 - сканирование не должно падать целиком
            log(f"Ошибка сканирования {scanner.__name__}: {exc}")
            continue
        for key, entry in found.items():
            if key == "epic:Fortnite" and key in games and games[key].get("installed") and not entry.get("installed"):
                games[key].setdefault("processes", entry.get("processes", []))
                continue
            games[key] = entry
    known_dirs = {_norm_path(str(g.get("install_dir"))) for g in games.values() if g.get("install_dir")}
    known_titles = {_compact_title_key(g.get("title", "")) for g in games.values() if g.get("title")}
    try:
        extra = scan_other_games()
    except Exception as exc:  # noqa: BLE001
        log(f"Ошибка сканирования других игр: {exc}")
        extra = {}
    for key, entry in extra.items():
        install = str(entry.get("install_dir") or "")
        if install and _norm_path(install) in known_dirs:
            continue
        title_key = _compact_title_key(entry.get("title", ""))
        if title_key and title_key in known_titles:
            continue
        games[key] = entry
        if install:
            known_dirs.add(_norm_path(install))
        if title_key:
            known_titles.add(title_key)
    report = {}
    for entry in games.values():
        src = str(entry.get("source") or "other")
        row = report.setdefault(src, {"found": 0, "installed": 0})
        row["found"] += 1
        if entry.get("installed", True):
            row["installed"] += 1
    ordered = sorted(report.items(), key=lambda kv: (-kv[1]["installed"], -kv[1]["found"], kv[0]))
    summary = [
        {
            "source": src,
            "label": SOURCE_LABELS_RU.get(src, src),
            "found": row["found"],
            "installed": row["installed"],
        }
        for src, row in ordered
    ]
    return games, summary


def discover_all():
    games, _report = discover_all_with_report()
    return games


def manual_aliases_for(key, title):
    out = []
    if key.lower() in MANUAL_ALIASES_BY_KEY:
        out += MANUAL_ALIASES_BY_KEY[key.lower()]
    t = clean_title(title).lower()
    if t in MANUAL_ALIASES_BY_TITLE:
        out += MANUAL_ALIASES_BY_TITLE[t]
    return out


def all_aliases(key, game):
    title = game.get("title", key)
    items = [clean_title(title), str(title)]
    items += manual_aliases_for(key, title)
    items += game.get("aliases", []) or []
    items += auto_aliases(title)
    return [a for a in dedupe(items) if len(normalize_text(a)) >= 2]


SPEECH_TITLES = {
    "Deadlock": "Д+едлок",
    "Fortnite": "Фортн+айт",
    "VALORANT": "Валор+ант",
    "Counter-Strike 2": "К+онтра стр+айк два",
    "Hollow Knight": "Х+оллоу н+айт",
    "Hollow Knight: Silksong": "Х+оллоу н+айт с+илксонг",
    "Minecraft (TLauncher)": "М+айнкрафт",
    "Minecraft Legends": "М+айнкрафт л+еджендс",
    "osu!(lazer)": "Осу л+азер",
    "League of Legends": "Л+ига л+егенд",
    "Silver Palace": "С+ильвер п+алас",
    "Genshin Impact": "Г+еншин имп+акт",
    "Honkai: Star Rail": "Х+онкай ст+ар р+ейл",
    "Zenless Zone Zero": "З+енлес з+он з+иро",
    "Wuthering Waves": "В+утеринг в+ейвс",
    "Honkai Impact 3rd": "Х+онкай имп+акт",
}


# ----------------------------------------------------------------------------
# Категории игр и подбор по настроению
# ----------------------------------------------------------------------------

CATEGORY_NAMES = [
    "гачи", "рогалики", "метроидвании", "батл-рояль", "MOBA", "сюжетные",
    "шутеры", "экшены", "хорроры", "выживание", "кооператив", "песочница",
    "VR", "головоломки", "гонки", "файтинги", "стратегии", "симуляторы",
    "РПГ", "инди", "аркады", "спортивные",
]

CATEGORY_ALIASES = {
    "гачи": ["гача", "гачу", "гачой", "гачей", "гачам", "гачами", "гачи игры",
             "гача игра", "гача", "гати", "гача лайф"],
    "рогалики": ["рогалик", "рогалика", "рогаликов", "рогаликам", "рогаликами",
                 "рогалик лайк", "роуглайк", "рогал"],
    "метроидвании": ["метроидвания", "метроидвание", "метроидваний", "метроид",
                     "метроиды", "метроида", "метроидов", "метроидван", "метроид вани",
                     "метроид ваня", "метроивания"],
    "батл-рояль": ["батл рояль", "батл роял", "батлрой", "батлройл", "бэтл рояль",
                   "бэтл роял", "батл ройал", "королевская битва", "королевскую битву",
                   "батл рояле", "батл рояля"],
    "MOBA": ["моба", "мобы", "мобу", "мобе", "мобой", "мобам", "моба игры",
             "moba", "моба", "мобой"],
    "сюжетные": ["сюжетная", "сюжет", "сюжета", "сюжетку", "сюжетные игры",
                 "сюжетная игра", "сюжетом", "сюжет"],
    "шутеры": ["шутер", "шутера", "шутеры", "шутеров", "шутере", "шутеры от первого лица",
               "стрелялки"],
    "экшены": ["экшен", "экшн", "экшены", "экшена", "экшн игры", "экшен игры", "action"],
    "хорроры": ["хоррор", "хоррора", "хорроры", "хоррорах", "ужасы", "ужастик",
                "хоррор игра"],
    "выживание": ["выживалка", "выживания", "выживанию", "выживанием", "сурвайв",
                  "survival"],
    "кооператив": ["кооп", "коопер", "кооперативные", "кооператива", "кооперативом",
                   "кооперативная игра", "кооп игра", "с друзьями"],
    "песочница": ["песочницы", "песочницу", "песочнице", "sandbox", "песочница игра"],
    "VR": ["вр", "виар", "ви ар", "vr игра", "виртуальная реальность"],
    "головоломки": ["головоломка", "головоломку", "головоломки", "головоломках",
                    "пазл", "пазлы", "пазла", "пазлов"],
    "гонки": ["гонка", "гонок", "гонках", "гонки", "рейсинг", "racing"],
    "файтинги": ["файтинг", "файтинга", "файтинги", "файтингов", "файтинг игра"],
    "стратегии": ["стратегия", "стратегию", "стратегии", "стратегий", "стратежка",
                  "стратегии игры"],
    "симуляторы": ["симулятор", "симулятора", "симуляторы", "симуляторов",
                   "симулятор игры"],
    "РПГ": ["рпг", "rpg", "ролевая", "ролевые", "ролевых", "ролевушки"],
    "инди": ["инди", "инди игры", "indie", "индюшатина"],
    "аркады": ["аркада", "аркаду", "аркады", "аркад", "аркадах"],
    "спортивные": ["спорт", "спорта", "спортивные", "спортивная", "футбол", "футбольные"],
}

CATEGORY_SEEDS = {
    "apocalypse party": ["рогалики", "кооператив", "шутеры"],
    "clair obscur expedition 33": ["сюжетные", "РПГ"],
    "clair obscur expedition 33 nos vies en lumiere": ["сюжетные", "РПГ"],
    "embr": ["кооператив", "симуляторы", "аркады"],
    "for the king": ["рогалики", "стратегии", "кооператив"],
    "gamble with your friends": ["кооператив", "аркады"],
    "rogue legacy": ["рогалики", "метроидвании", "инди"],
    "yapyap": ["кооператив", "инди"],
    "arizona sunshine vr remake": ["VR", "шутеры", "кооператив", "экшены"],
    "assassins creed": ["сюжетные", "экшены"],
    "assassins creed black flag resynced": ["сюжетные", "экшены"],
    "atomic heart": ["шутеры", "экшены", "сюжетные"],
    "baldurs gate 3": ["сюжетные", "РПГ", "стратегии"],
    "bapbap": ["экшены", "кооператив"],
    "beat saber": ["VR", "аркады"],
    "bloons td 6": ["стратегии", "аркады", "кооператив"],
    "bombanana": ["аркады", "кооператив"],
    "carry the glass": ["головоломки", "кооператив", "инди"],
    "counter strike 2": ["шутеры"],
    "dead island 2": ["экшены", "кооператив", "выживание"],
    "dead space": ["хорроры", "шутеры", "сюжетные"],
    "deadlock": ["MOBA", "шутеры"],
    "deaths door": ["метроидвании", "экшены", "инди"],
    "detroit become human": ["сюжетные"],
    "dont starve": ["выживание", "рогалики", "инди"],
    "dont starve together": ["выживание", "кооператив", "инди"],
    "dying light": ["экшены", "выживание", "кооператив", "сюжетные"],
    "escape from yandere": ["хорроры", "инди"],
    "farlight 84": ["батл-рояль", "шутеры"],
    "femboy futa house": ["сюжетные", "инди"],
    "for the king ii": ["рогалики", "стратегии", "кооператив"],
    "forgetax": ["симуляторы", "инди"],
    "fortnite": ["батл-рояль", "шутеры", "кооператив"],
    "forza horizon 5": ["гонки"],
    "futa fucks femboys": ["сюжетные", "инди"],
    "hollow knight": ["метроидвании", "инди"],
    "hollow knight silksong": ["метроидвании", "инди"],
    "it takes two": ["кооператив", "сюжетные", "головоломки"],
    "job simulator": ["VR", "симуляторы"],
    "kovaaks": ["шутеры", "симуляторы"],
    "league of legends": ["MOBA"],
    "left 4 dead 2": ["шутеры", "кооператив", "хорроры"],
    "lies of p": ["сюжетные", "экшены", "РПГ"],
    "magicka 2": ["кооператив", "аркады", "РПГ"],
    "metro awakening": ["VR", "шутеры", "сюжетные"],
    "minecraft": ["песочница", "выживание", "кооператив"],
    "minecraft legends": ["стратегии", "песочница", "кооператив"],
    "moon sweepers": ["инди", "аркады"],
    "my hero ultra rumble": ["батл-рояль", "экшены"],
    "noita": ["рогалики", "инди"],
    "osu lazer": ["аркады", "инди"],
    "peglin": ["рогалики", "головоломки", "инди"],
    "plateup": ["кооператив", "симуляторы", "аркады"],
    "potato please": ["инди", "симуляторы"],
    "pukey goddess shot trick": ["шутеры", "инди"],
    "r e p o": ["кооператив", "хорроры", "инди"],
    "red dead redemption 2": ["сюжетные", "экшены"],
    "rematch": ["спортивные", "кооператив"],
    "resident evil 5": ["сюжетные", "экшены", "шутеры", "кооператив", "хорроры"],
    "resident evil 7 biohazard": ["хорроры", "сюжетные", "шутеры"],
    "restory chill electronics repairs": ["симуляторы", "головоломки", "инди"],
    "rounds": ["файтинги", "кооператив", "аркады"],
    "silver palace": ["гачи", "РПГ", "сюжетные"],
    "slay the spire 2": ["рогалики", "стратегии"],
    "stardew valley": ["симуляторы", "РПГ", "инди"],
    "the binding of isaac rebirth": ["рогалики", "инди"],
    "the dark queen of mortholme": ["сюжетные", "инди"],
    "the forest": ["выживание", "хорроры", "кооператив"],
    "tower lab": ["стратегии", "инди"],
    "uno": ["аркады", "кооператив"],
    "valheim": ["выживание", "кооператив", "песочница"],
    "valorant": ["шутеры"],
    "vimeworld": ["песочница", "кооператив"],
    "we were here tomorrow": ["кооператив", "головоломки", "сюжетные"],
    "genshin impact": ["гачи", "РПГ", "сюжетные", "экшены"],
    "honkai star rail": ["гачи", "РПГ", "сюжетные"],
    "zenless zone zero": ["гачи", "экшены", "РПГ"],
    "wuthering waves": ["гачи", "экшены", "РПГ", "сюжетные"],
    "honkai impact 3rd": ["гачи", "экшены", "РПГ"],
}

_CATEGORY_NORM = {normalize_text(name): name for name in CATEGORY_NAMES}
_CATEGORY_ALIAS_CANON = {}
for _cat, _aliases in CATEGORY_ALIASES.items():
    _CATEGORY_ALIAS_CANON[normalize_text(_cat)] = _cat
    for _alias in _aliases:
        _CATEGORY_ALIAS_CANON.setdefault(normalize_text(_alias), _cat)


def normalize_category_name(raw):
    """Приводит название категории к каноническому виду; неизвестные оставляет как есть."""
    text = str(raw or "").strip()
    if not text:
        return ""
    norm = normalize_text(text)
    if not norm:
        return ""
    if norm in _CATEGORY_NORM:
        return _CATEGORY_NORM[norm]
    if norm in _CATEGORY_ALIAS_CANON:
        return _CATEGORY_ALIAS_CANON[norm]
    return re.sub(r"\s+", " ", text)[:40]


def normalize_category_list(items):
    out = []
    seen = set()
    if isinstance(items, str):
        items = [items]
    for item in items or []:
        name = normalize_category_name(item)
        if not name:
            continue
        key = normalize_text(name)
        if key in seen:
            continue
        seen.add(key)
        out.append(name)
    return out


def _latin_fold(text):
    out = []
    for ch in str(text or ""):
        if ord(ch) < 0x250:
            decomposed = unicodedata.normalize("NFKD", ch)
            out.append("".join(c for c in decomposed if not unicodedata.combining(c)))
        else:
            out.append(ch)
    return "".join(out)


def _seed_keys_for_title(title, key=""):
    keys = []

    def add(value):
        k = normalize_text(value)
        if k and k not in keys:
            keys.append(k)

    t = str(title or "")
    cleaned = clean_title(t)
    for variant in (cleaned, t):
        add(variant)
        add(_latin_fold(variant))
        add(variant.replace("'", "").replace("’", ""))
        add(_latin_fold(variant.replace("'", "").replace("’", "")))
    for part in re.split(r"[:–—-]", t, maxsplit=1):
        part_clean = clean_title(part)
        add(part_clean)
        add(_latin_fold(part_clean))
    return keys


def default_categories_for(title, key=""):
    for k in _seed_keys_for_title(title, key):
        if k in CATEGORY_SEEDS:
            return normalize_category_list(CATEGORY_SEEDS[k])
    return []


def get_game_categories(game):
    if not isinstance(game, dict):
        return []
    return normalize_category_list(game.get("categories") or [])


def category_names_for_games(games):
    names = list(CATEGORY_NAMES)
    seen = {normalize_text(n) for n in names}
    for game in (games or {}).values():
        for cat in get_game_categories(game):
            key = normalize_text(cat)
            if key and key not in seen:
                seen.add(key)
                names.append(cat)
    return names


def available_categories(games):
    counts = Counter()
    for game in (games or {}).values():
        if not isinstance(game, dict) or game.get("installed", True) is False:
            continue
        for cat in get_game_categories(game):
            counts[cat] += 1
    ordered = [c for c in CATEGORY_NAMES if counts.get(c)]
    extras = sorted((c for c in counts if c not in CATEGORY_NAMES), key=str.lower)
    return ordered + extras


def category_match_text(text, extra_categories=None):
    """Находит категорию в фразе («давай в рогалики» → «рогалики»)."""
    tokens = normalize_text(text).split()
    if not tokens:
        return None
    norm_text = " " + " ".join(tokens) + " "
    candidates = [(cat, CATEGORY_ALIASES.get(cat, [])) for cat in CATEGORY_NAMES]
    for extra in extra_categories or []:
        if extra and extra not in CATEGORY_NAMES:
            candidates.append((extra, [extra]))
    best = None
    for cat, aliases in candidates:
        for alias in [cat, *aliases]:
            na = normalize_text(alias)
            if not na:
                continue
            words = na.split()
            score = 0
            if len(words) > 1:
                if f" {na} " in norm_text:
                    score = 100 + len(na)
            else:
                w = words[0]
                if w in tokens:
                    score = 100 + len(w)
                elif len(w) >= 4 and any(tok.startswith(w) for tok in tokens):
                    score = 60 + len(w)
            if score and (best is None or score > best[0]):
                best = (score, cat)
    return best[1] if best else None


def speech_title(key, title):
    """Как произнести название игры вслух (кириллицей, с ударениями для Silero)."""
    if title in SPEECH_TITLES:
        return SPEECH_TITLES[title]
    for alias in manual_aliases_for(key, title):
        na = normalize_text(alias)
        if (CYR_RE.search(na) and not LAT_RE.search(na)
                and not any(ch.isdigit() for ch in na) and len(na) >= 4):
            return na
    return translit_title(title) or title


# ----------------------------------------------------------------------------
# Активности («давай работать», «давай рисовать»): каталог программ и режимы
# ----------------------------------------------------------------------------


WORK_APP_DEFS = [
    {"id": "chrome", "title": "Google Chrome",
     "globs": [r"%ProgramFiles%\Google\Chrome\Application\chrome.exe",
               r"%ProgramFiles(x86)%\Google\Chrome\Application\chrome.exe",
               r"%LOCALAPPDATA%\Google\Chrome\Application\chrome.exe"],
     "processes": ["chrome.exe"]},
    {"id": "edge", "title": "Microsoft Edge",
     "globs": [r"%ProgramFiles(x86)%\Microsoft\Edge\Application\msedge.exe",
               r"%ProgramFiles%\Microsoft\Edge\Application\msedge.exe"],
     "processes": ["msedge.exe"]},
    {"id": "obsidian", "title": "Obsidian",
     "globs": [r"%LOCALAPPDATA%\Programs\Obsidian\Obsidian.exe",
               r"%LOCALAPPDATA%\Obsidian\Obsidian.exe",
               r"%ProgramFiles%\Obsidian\Obsidian.exe"],
     "processes": ["Obsidian.exe"]},
    {"id": "krita", "title": "Krita",
     "globs": [r"%ProgramFiles%\Krita (x64)\bin\krita.exe",
               r"%ProgramFiles%\Krita\bin\krita.exe",
               r"%LOCALAPPDATA%\Programs\Krita\bin\krita.exe"],
     "processes": ["krita.exe"]},
    {"id": "telegram", "title": "Telegram",
     "globs": [r"%LOCALAPPDATA%\Programs\Telegram Desktop\Telegram.exe",
               r"%LOCALAPPDATA%\Telegram Desktop\Telegram.exe"],
     "processes": ["Telegram.exe"]},
    {"id": "vscode", "title": "Visual Studio Code",
     "globs": [r"%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe",
               r"%ProgramFiles%\Microsoft VS Code\Code.exe"],
     "processes": ["Code.exe"]},
    {"id": "wps_docs", "title": "WPS Документы",
     "globs": [r"%LOCALAPPDATA%\Kingsoft\WPS Office\*\office6\wps.exe",
               r"%ProgramFiles%\Kingsoft\WPS Office\*\office6\wps.exe",
               r"%ProgramFiles(x86)%\Kingsoft\WPS Office\*\office6\wps.exe"],
     "processes": ["wps.exe"]},
    {"id": "wps_sheets", "title": "WPS Таблицы",
     "globs": [r"%LOCALAPPDATA%\Kingsoft\WPS Office\*\office6\et.exe",
               r"%ProgramFiles%\Kingsoft\WPS Office\*\office6\et.exe",
               r"%ProgramFiles(x86)%\Kingsoft\WPS Office\*\office6\et.exe"],
     "processes": ["et.exe"]},
    {"id": "wps_slides", "title": "WPS Презентации",
     "globs": [r"%LOCALAPPDATA%\Kingsoft\WPS Office\*\office6\wpp.exe",
               r"%ProgramFiles%\Kingsoft\WPS Office\*\office6\wpp.exe",
               r"%ProgramFiles(x86)%\Kingsoft\WPS Office\*\office6\wpp.exe"],
     "processes": ["wpp.exe"]},
    {"id": "wps_pdf", "title": "WPS PDF",
     "globs": [r"%LOCALAPPDATA%\Kingsoft\WPS Office\*\office6\wpspdf.exe",
               r"%ProgramFiles%\Kingsoft\WPS Office\*\office6\wpspdf.exe",
               r"%ProgramFiles(x86)%\Kingsoft\WPS Office\*\office6\wpspdf.exe"],
     "processes": ["wpspdf.exe"]},
    {"id": "discord", "title": "Discord",
     "globs": [r"%LOCALAPPDATA%\Discord\app-*\Discord.exe"],
     "processes": ["Discord.exe"]},
    {"id": "steam", "title": "Steam",
     "globs": [r"%ProgramFiles(x86)%\Steam\steam.exe", r"%ProgramFiles%\Steam\steam.exe"],
     "processes": ["steam.exe"]},
    {"id": "notepad", "title": "Блокнот",
     "globs": [r"%WINDIR%\system32\notepad.exe"],
     "processes": ["notepad.exe"]},
    {"id": "calculator", "title": "Калькулятор",
     "globs": [r"%WINDIR%\system32\calc.exe"],
     "processes": ["CalculatorApp.exe", "Calculator.exe", "calc.exe"]},
    {"id": "paint", "title": "Paint",
     "globs": [r"%LOCALAPPDATA%\Microsoft\WindowsApps\mspaint.exe",
               r"%WINDIR%\system32\mspaint.exe",
               r"%ProgramFiles%\WindowsApps\mspaint.exe"],
     "processes": ["mspaint.exe", "PaintApp.exe", "Paint.exe"]},
    {"id": "roblox_studio", "title": "Roblox Studio",
     "globs": [r"%LOCALAPPDATA%\Roblox\Versions\*\RobloxStudioBeta.exe"],
     "processes": ["RobloxStudioBeta.exe"]},
]


def default_activities():
    return {
        "work": {
            "title": "Работа",
            "aliases": ["работать", "работа", "работы", "за работу", "поработать", "поработаем"],
            "apps": ["chrome", "wps_docs"],
            "close_games": True,
            "play_music": True,
        },
        "write": {
            "title": "Писать",
            "aliases": ["писать", "писание", "писательство", "поработать над текстом"],
            "apps": ["obsidian", "notepad"],
            "close_games": True,
            "play_music": False,
        },
        "draw": {
            "title": "Рисовать",
            "aliases": ["рисовать", "рисование", "порисовать", "заняться рисованием"],
            "apps": ["krita"],
            "close_games": True,
            "play_music": True,
        },
        "study": {
            "title": "Учёба",
            "aliases": ["учиться", "учеба", "учится", "делать уроки", "заниматься"],
            "apps": ["chrome", "wps_docs", "notepad"],
            "close_games": True,
            "play_music": False,
        },
        "rest": {
            "title": "Отдых",
            "aliases": ["отдыхать", "отдых", "отдохнуть", "расслабиться"],
            "apps": ["steam", "discord"],
            "close_games": False,
            "play_music": True,
        },
    }


def _expand_percent_env(text):
    def repl(match):
        return os.environ.get(match.group(1), "")
    return re.sub(r"%([^%]+)%", repl, str(text or ""))


def _resolve_app_target(defn):
    patterns = []
    for raw in defn.get("globs") or []:
        expanded = _expand_percent_env(raw)
        if not expanded:
            continue
        patterns.append(expanded)
    matches = []
    for pat in patterns:
        if any(ch in pat for ch in "*?["):
            for found in glob.glob(pat):
                p = Path(found)
                if p.is_file():
                    try:
                        matches.append((p.stat().st_mtime, found))
                    except OSError:
                        matches.append((0.0, found))
        else:
            p = Path(pat)
            if p.is_file():
                try:
                    matches.append((p.stat().st_mtime, str(p)))
                except OSError:
                    matches.append((0.0, str(p)))
    if not matches:
        return ""
    matches.sort(key=lambda item: item[0], reverse=True)
    return matches[0][1]


def scan_work_apps():
    apps = {}
    for defn in WORK_APP_DEFS:
        target = _resolve_app_target(defn)
        installed = bool(target)
        apps[defn["id"]] = {
            "id": defn["id"],
            "title": defn["title"],
            "target": target,
            "args": [],
            "workdir": str(Path(target).parent) if target else "",
            "processes": list(defn.get("processes") or []),
            "installed": installed,
            "preset": True,
        }
    return apps


def build_app_catalog(custom_apps=None):
    catalog = scan_work_apps()
    if isinstance(custom_apps, dict):
        for app_id, raw in custom_apps.items():
            if not isinstance(raw, dict):
                continue
            target = str(raw.get("target") or "").strip()
            if not target:
                continue
            title = str(raw.get("title") or Path(target).stem).strip() or Path(target).stem
            processes = [str(x) for x in (raw.get("processes") or []) if str(x).strip()]
            if not processes:
                processes = [Path(target).name]
            catalog[str(app_id)] = {
                "id": str(app_id),
                "title": title,
                "target": target,
                "args": [str(a) for a in (raw.get("args") or []) if str(a).strip()],
                "workdir": str(raw.get("workdir") or Path(target).parent),
                "processes": processes,
                "installed": Path(target).is_file(),
                "preset": False,
                "custom": True,
            }
    return catalog


ACTIVITY_LEAD_WORDS = (
    "давай", "давайка", "давайте", "попробуем", "попробуй", "начнем", "начнём",
    "начни", "начинаем", "начинай", "пошли", "поехали", "хочу", "ну", "а", "и",
    "пожалуйста", "можно", "перейти", "переключись", "переключитесь", "включи",
    "включим", "займемся", "займёмся", "займись", "режим", "режима",
)
ACTIVITY_EXIT_WORDS = (
    "хватит", "заверши", "завершить", "завершили", "закончи", "закончить",
    "перестать", "перестань", "перестаем", "перестаём", "останови", "остановимся",
    "прекрати", "прекратить", "надоело", "хватит",
)
ACTIVITY_GRAMMAR_WORDS = sorted({
    "давай", "давайка", "давайте", "попробуем", "начни", "начинаем", "начинай",
    "начнем", "начнём", "пошли", "хочу", "ну", "заверши", "завершить", "завершили",
    "закончи", "закончить", "хватит", "перестать", "перестань", "перестаем",
    "останови", "остановимся", "прекрати", "переключись", "включи", "режим",
    "работать", "работа", "работай", "работаю", "работаем", "поработать",
    "занятия", "занятие", "заниматься", "занимаюсь",
    "рисовать", "рисование", "рисую", "рисуем", "нарисовать", "порисовать",
    "писать", "пишу", "пишем", "писание", "письмо", "написание", "писательство",
    "учиться", "учеба", "учёба", "учусь", "учится", "учить", "учение", "уроки",
    "отдыхать", "отдых", "отдохнуть", "отдыхаем", "расслабиться",
})

ACTIVITY_TITLE_SPEECH = {
    "Работа": "работа",
    "Писать": "писать",
    "Рисовать": "рисовать",
    "Учёба": "учёба",
    "Учеба": "учёба",
    "Отдых": "отдых",
}


def match_activity(tokens, activities):
    """Ищет деятельность по фразе. Возвращает (activity_id, activity) или (None, None)."""
    if not isinstance(activities, dict) or not tokens:
        return None, None
    toks = [normalize_text(t) for t in tokens if str(t).strip()]
    toks = [t for t in toks if t]
    if not toks:
        return None, None
    best = None
    for act_id, act in activities.items():
        if not isinstance(act, dict):
            continue
        aliases = []
        for raw in act.get("aliases") or []:
            na = normalize_text(raw)
            if na:
                aliases.append(na)
        title = normalize_text(act.get("title") or "")
        if title:
            aliases.append(title)
        for alias in aliases:
            words = alias.split()
            if not words or len(words) > len(toks):
                continue
            if phrase_in(toks, alias):
                score = len(words) * 100 + len(alias)
                if best is None or score > best[0]:
                    best = (score, str(act_id), act)
    if best is None:
        return None, None
    return best[1], best[2]


def find_app_processes(app):
    """Процессы программы из каталога активностей (по именам процессов и пути exe)."""
    if psutil is None or not isinstance(app, dict):
        return []
    names = {str(n).lower() for n in (app.get("processes") or []) if str(n).strip()}
    target = _norm_path(app.get("target") or "") if app.get("target") else ""
    out = []
    if not names and not target:
        return out
    for proc in psutil.process_iter(["pid", "name", "exe"]):
        try:
            info = proc.info or {}
            name = str(info.get("name") or "").lower()
            exe = _norm_path(info.get("exe") or "") if info.get("exe") else ""
            if name in names or (target and exe and exe == target):
                out.append(proc)
        except Exception:
            continue
    return out


def start_work_app(app_id, app):
    """Запускает программу из каталога активностей. Возвращает (ok, сообщение)."""
    title = str(app.get("title") or app_id)
    if app.get("installed") is False:
        return False, f"{title} не установлена."
    target = str(app.get("target") or "")
    if not target or not Path(target).is_file():
        return False, f"Не нашла файл программы «{title}»."
    if find_app_processes(app):
        return True, f"{title} уже открыта."
    args = [str(a) for a in (app.get("args") or []) if str(a).strip()]
    workdir = str(app.get("workdir") or Path(target).parent)
    if Path(target).suffix.lower() == ".lnk":
        try:
            os.startfile(target)
        except Exception as exc:  # noqa: BLE001
            log(f"Ошибка открытия ярлыка {title}: {exc}")
            return False, f"Не удалось открыть {title}."
        log(f"Открываю ярлык: {title} ({target})")
        return True, f"{title} открыта."
    flags = DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP if IS_WINDOWS else 0
    try:
        subprocess.Popen(
            [target, *args], cwd=workdir, close_fds=True, creationflags=flags,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
    except OSError as exc:
        if getattr(exc, "winerror", None) == 740 and IS_WINDOWS:
            log(f"Для открытия {title} нужны права администратора — показываю запрос UAC")
            if _shell_execute_runas(target, args, workdir):
                return True, f"{title}: запрошены права администратора."
            return False, f"Не удалось открыть {title}: нужны права администратора."
        log(f"Ошибка открытия {title}: {exc}")
        return False, f"Не удалось открыть {title}."
    except Exception as exc:  # noqa: BLE001
        log(f"Ошибка открытия {title}: {exc}")
        return False, f"Не удалось открыть {title}."
    log(f"Открываю программу: {title} ({target})")
    return True, f"{title} открыта."


def close_work_app(app_id, app, timeout=5.0):
    """Закрывает программу из каталога активностей. Возвращает (ok, сообщение)."""
    title = str(app.get("title") or app_id)
    procs = find_app_processes(app)
    if not procs:
        return False, f"{title} сейчас не открыта."
    pids = {int(p.pid) for p in procs}
    names = sorted({str((p.info or {}).get("name") or p.pid) for p in procs})
    log(f"Закрываю программу {title}: процессы {names}")
    try:
        close_windows_of(pids)
    except Exception:
        pass
    deadline = time.time() + float(timeout)
    while time.time() < deadline:
        if not any(_pid_alive(pid) for pid in pids):
            break
        time.sleep(0.25)
    for proc in procs:
        try:
            if proc.is_running():
                kill_process_tree(proc)
        except Exception:
            continue
    return True, f"{title} закрыта."


# ----------------------------------------------------------------------------
# games.json: загрузка, слияние, сохранение
# ----------------------------------------------------------------------------


def load_games_file(create=True):
    data = load_json(GAMES_FILE, None)
    if data is None:
        if not create:
            return None
        data = {"settings": dict(DEFAULT_SETTINGS), "games": {}}
    if not isinstance(data, dict):
        data = {"settings": dict(DEFAULT_SETTINGS), "games": {}}
    result = dict(data)
    settings = dict(DEFAULT_SETTINGS)
    settings.update(data.get("settings") or {})
    result["settings"] = settings
    result["games"] = data.get("games") or {}
    if not isinstance(result.get("activities"), dict):
        result["activities"] = default_activities()
    if not isinstance(result.get("apps"), dict):
        result["apps"] = {}
    return result


def merge_games(data, discovered=None):
    if discovered is None:
        discovered = discover_all()
    existing = data.setdefault("games", {})
    ignored = set((data.get("settings") or {}).get("ignored_keys") or [])
    for key in list(existing):
        if key in ignored:
            existing.pop(key, None)
    for key, auto in discovered.items():
        if key in ignored:
            continue
        old = existing.get(key)
        if old is None:
            old = dict(auto)
            existing[key] = old
        else:
            old_launch = old.get("launch") or {}
            new_launch = auto.get("launch") or {}
            legacy_epic = (auto.get("source") == "epic" and auto.get("epic_namespace")
                           and _epic_legacy_launch_target(old_launch.get("target")))
            epic_direct = bool(new_launch.get("epic_url")) and old_launch.get("type") == "url"
            auto_confirm_upgrade = bool(new_launch.get("auto_confirm")) and (
                old_launch.get("type") == "url"
                or bool(old_launch.get("epic_url"))
                or str(old_launch.get("target") or "").startswith("com.epicgames.launcher://")
            )
            old["source"] = auto.get("source", old.get("source"))
            old["title"] = old.get("title") or auto.get("title")
            old["install_dir"] = auto.get("install_dir") or old.get("install_dir", "")
            old["installed"] = auto.get("installed", True)
            if new_launch and (not old_launch or legacy_epic or epic_direct or auto_confirm_upgrade):
                old["launch"] = new_launch
            old_procs = old.get("processes") or []
            auto_procs = auto.get("processes") or []
            if auto_procs:
                old["processes"] = dedupe(list(old_procs) + list(auto_procs))
            auto_launcher_procs = auto.get("launcher_processes") or []
            if auto_launcher_procs:
                old["launcher_processes"] = dedupe(
                    list(old.get("launcher_processes") or []) + list(auto_launcher_procs)
                )
                old["processes"] = dedupe(
                    [p for p in (old.get("processes") or [])
                     if normalize_text(p) not in {normalize_text(x) for x in old["launcher_processes"]}]
                )
            if not isinstance(old.get("categories"), list) and isinstance(auto.get("categories"), list):
                old["categories"] = list(auto["categories"])
            if not old.get("steam_id") and auto.get("steam_id"):
                old["steam_id"] = auto["steam_id"]
            for extra_field in ("app_name", "epic_namespace", "epic_item_id",
                                "epic_artifact_id", "cmdline_keywords", "launcher"):
                if auto.get(extra_field) and not old.get(extra_field):
                    old[extra_field] = auto[extra_field]
    for key, game in existing.items():
        game["aliases"] = all_aliases(key, game)
        game.setdefault("installed", True)
        if not isinstance(game.get("categories"), list):
            game["categories"] = default_categories_for(game.get("title", key), key)
        else:
            game["categories"] = normalize_category_list(game["categories"])
    ordered = sorted(
        existing.items(),
        key=lambda kv: (not kv[1].get("installed", True), str(kv[1].get("title", "")).lower()),
    )
    data["games"] = dict(ordered)
    return data


def load_or_create_games():
    data = load_games_file(create=True)
    was_empty = not data["games"]
    data = merge_games(data)
    save_json(GAMES_FILE, data)
    return data, was_empty


# ----------------------------------------------------------------------------
# Запуск и закрытие игр
# ----------------------------------------------------------------------------


def _norm_path(p):
    try:
        return os.path.normcase(os.path.normpath(str(p)))
    except Exception:
        return str(p).lower()


def find_game_processes(game, include_launchers=False):
    if psutil is None:
        return []
    install = _norm_path(game.get("install_dir")) if game.get("install_dir") else ""
    if install:
        install_prefix = install.rstrip("\\/") + os.sep
    names = {str(n).lower() for n in (game.get("processes") or []) if n}
    launcher_names = {str(n).lower() for n in (game.get("launcher_processes") or []) if n}
    keywords = [str(k).lower() for k in (game.get("cmdline_keywords") or []) if k]
    procs = []
    for proc in psutil.process_iter(["pid", "name", "exe", "cmdline"]):
        try:
            info = proc.info
            name = (info.get("name") or "").lower()
            exe = info.get("exe") or ""
            if not include_launchers and name and name in launcher_names:
                continue
            hit = False
            if install and exe and _norm_path(exe).startswith(install_prefix):
                hit = True
            if not hit and name and name in names:
                hit = True
            if not hit and keywords and name in ("java.exe", "javaw.exe", "tlauncher.exe"):
                cmd = " ".join(info.get("cmdline") or []).lower()
                if any(k in cmd for k in keywords):
                    hit = True
            if hit:
                procs.append(proc)
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
            continue
        except Exception:
            continue
    return procs


def _pid_alive(pid):
    try:
        p = psutil.Process(pid)
        return p.is_running() and p.status() != psutil.STATUS_ZOMBIE
    except psutil.NoSuchProcess:
        return False
    except psutil.AccessDenied:
        return True
    except Exception:
        return False


def close_windows_of(pids):
    if not IS_WINDOWS or not pids:
        return 0
    try:
        user32 = ctypes.windll.user32
        WM_CLOSE = 0x0010
        sent = []

        @ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
        def callback(hwnd, _lparam):
            pid = ctypes.c_ulong()
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            if pid.value in pids and user32.IsWindowVisible(hwnd):
                user32.PostMessageW(hwnd, WM_CLOSE, 0, 0)
                sent.append(pid.value)
            return True

        user32.EnumWindows(callback, 0)
        return len(sent)
    except Exception:
        return 0


def _shell_execute_runas(exe, args=None, workdir=None):
    """Запуск exe с запросом прав администратора (UAC) и нужной рабочей папкой."""
    if not IS_WINDOWS:
        return False
    try:
        params = subprocess.list2cmdline([str(a) for a in (args or [])]) if args else None
        res = ctypes.windll.shell32.ShellExecuteW(
            None, "runas", str(exe), params,
            str(workdir or Path(exe).parent), 1,
        )
        return int(res) > 32
    except Exception:  # noqa: BLE001
        return False


def _launcher_helper_python():
    for rel in (
        Path("runtime") / "python" / "pythonw.exe",
        Path("runtime") / "python" / "python.exe",
        Path(".venv") / "Scripts" / "pythonw.exe",
        Path(".venv") / "Scripts" / "python.exe",
    ):
        cand = BASE_DIR / rel
        if cand.is_file():
            return cand
    return Path(sys.executable)


def _spawn_launcher_helper(preset):
    """Запускает elevated-помощника, который нажимает «Начать игру» в лаунчере."""
    preset = str(preset or "").strip()
    if not preset:
        return
    helper = BASE_DIR / "launcher_click_helper.py"
    if not helper.is_file():
        log(f"Лаунчер: не найден {helper.name} — некому нажать «Начать игру»")
        return
    py = _launcher_helper_python()
    log_path = BASE_DIR / "launcher_helper.log"
    args = [str(helper), "--preset", preset, "--log", str(log_path)]

    def runner():
        try:
            if not IS_WINDOWS:
                subprocess.Popen(
                    [str(py), *args], cwd=str(BASE_DIR), close_fds=True,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                )
                return
            try:
                is_admin = bool(ctypes.windll.shell32.IsUserAnAdmin())
            except Exception:  # noqa: BLE001
                is_admin = False
            if is_admin:
                flags = DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
                subprocess.Popen(
                    [str(py), *args], cwd=str(BASE_DIR), close_fds=True,
                    creationflags=flags, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                )
                log(f"Лаунчер: помощник нажатия запущен (preset={preset})")
                return
            # Прямой ShellExecute «runas» на python.exe в некоторых конфигурациях
            # возвращает ошибку 5, поэтому поднимаем PowerShell от администратора
            # и уже в нём запускаем Python-помощника (права наследуются).
            def ps_quote(value):
                return "'" + str(value).replace("'", "''") + "'"
            ps_script = (
                f"& {ps_quote(py)} {ps_quote(helper)} --preset {ps_quote(preset)} "
                f"--log {ps_quote(log_path)}"
            )
            encoded = base64.b64encode(ps_script.encode("utf-16le")).decode("ascii")
            ps = Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "WindowsPowerShell" / "v1.0" / "powershell.exe"
            params = ("-NoProfile -ExecutionPolicy Bypass -WindowStyle Hidden "
                      f"-EncodedCommand {encoded}")
            res = ctypes.windll.shell32.ShellExecuteW(
                None, "runas", str(ps), params, str(BASE_DIR), 0,
            )
            if int(res) > 32:
                log(f"Лаунчер: помощник нажатия запущен через UAC (preset={preset})")
            else:
                log(f"Лаунчер: не удалось запустить помощника нажатия (ShellExecute={int(res)})")
        except Exception as exc:  # noqa: BLE001
            log(f"Лаунчер: ошибка запуска помощника нажатия: {exc}")

    threading.Thread(target=runner, daemon=True).start()


def _riot_lockfile_info():
    """Порт и пароль локального HTTP API запущенного Riot Client (из lockfile)."""
    local = Path(os.environ.get("LOCALAPPDATA", ""))
    lock = local / "Riot Games" / "Riot Client" / "Config" / "lockfile"
    try:
        raw = lock.read_text(encoding="utf-8", errors="ignore").strip()
    except OSError:
        return None
    parts = raw.split(":")
    if len(parts) == 5:
        port, password, protocol = parts[2], parts[3], parts[4]
    elif len(parts) == 4:
        port, password, protocol = parts[1], parts[2], parts[3]
    else:
        return None
    if not str(port).isdigit() or not password:
        return None
    return {"port": int(port), "password": password, "protocol": protocol or "https"}


def _riot_client_launch(product, patchline="live"):
    """Запуск игры Riot через API уже открытого Riot Client (иначе клиент пишет «already running»)."""
    info = _riot_lockfile_info()
    if not info or not product:
        return False
    url = (f"{info['protocol']}://127.0.0.1:{info['port']}"
           f"/product-launcher/v1/products/{product}/patchlines/{patchline or 'live'}")
    token = base64.b64encode(f"riot:{info['password']}".encode("utf-8")).decode("ascii")
    req = urllib.request.Request(
        url, data=b"", method="POST",
        headers={"Authorization": f"Basic {token}", "Content-Type": "application/json"},
    )
    try:
        ctx = ssl._create_unverified_context()
        with urllib.request.urlopen(req, context=ctx, timeout=4) as resp:
            return 200 <= resp.status < 300
    except urllib.error.HTTPError as exc:
        log(f"Riot API: HTTP {exc.code} при запуске {product}")
        return False
    except Exception as exc:  # noqa: BLE001
        if "timed out" in str(exc).lower():
            log(f"Riot API: запрос на запуск {product} отправлен (ответа нет — клиент запускает игру)")
            return True
        log(f"Riot API недоступен: {exc}")
        return False


def launch_game(key, game):
    title = game.get("title", key)
    launch = game.get("launch") or {}
    is_music = (str(game.get("source") or "") == "music"
                or str(launch.get("after_launch") or "").lower() == "music_play")
    if game.get("installed") is False:
        if is_music:
            return f"Программа {title} не установлена."
        return f"Игра {title} не установлена."
    if find_game_processes(game):
        if is_music:
            _schedule_music_play(game, already_running=True)
            record_history(title, "launch", key)
            return f"Включаю музыку: {title}."
        return f"{title} уже запущена."
    typ = launch.get("type")
    target = launch.get("target")
    args = [str(a) for a in (launch.get("args") or [])]
    try:
        if typ == "steam" and target:
            os.startfile(f"steam://rungameid/{target}")
        elif typ == "url" and target:
            try:
                os.startfile(target)
            except OSError:
                started = False
                if str(target).lower().startswith("com.epicgames.launcher://"):
                    epic_exe = _epic_launcher_exe()
                    if epic_exe is not None:
                        flags = DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP if IS_WINDOWS else 0
                        subprocess.Popen(
                            [str(epic_exe), str(target)], cwd=str(epic_exe.parent),
                            close_fds=True, creationflags=flags,
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                        )
                        started = True
                fb = launch.get("fallback_exe")
                if not started and fb and Path(fb).is_file():
                    flags = DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP if IS_WINDOWS else 0
                    subprocess.Popen(
                        [str(fb)], cwd=str(Path(fb).parent), close_fds=True,
                        creationflags=flags, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                    )
                    started = True
                if not started:
                    raise
            auto_confirm = launch.get("auto_confirm") or {}
            if auto_confirm.get("preset"):
                _spawn_launcher_helper(auto_confirm.get("preset"))
        elif typ == "exe" and target:
            exe = Path(target)
            if not exe.exists():
                epic_url = launch.get("epic_url")
                if epic_url:
                    log(f"Файл {exe} не найден — запускаю {title} через Epic-ссылку")
                    os.startfile(str(epic_url))
                    record_history(game.get("title", key), "launch", key)
                    if is_music:
                        _schedule_music_play(game, already_running=False)
                        return f"Включаю музыку: {title}."
                    return f"Запускаю {title}."
                return f"Не нашла файл запуска {title}."
            workdir = launch.get("workdir") or str(exe.parent)
            if str(game.get("source") or "").lower() == "riot":
                product = patchline = ""
                for a in args:
                    if a.startswith("--launch-product="):
                        product = a.split("=", 1)[1]
                    elif a.startswith("--launch-patchline="):
                        patchline = a.split("=", 1)[1]
                if product and _riot_client_launch(product, patchline or "live"):
                    log(f"Riot Client уже запущен — запускаю {title} через локальный API Riot")
                    record_history(game.get("title", key), "launch", key)
                    if is_music:
                        _schedule_music_play(game, already_running=False)
                        return f"Включаю музыку: {title}."
                    return f"Запускаю {title}."
            flags = DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP if IS_WINDOWS else 0
            try:
                subprocess.Popen(
                    [str(exe), *args], cwd=workdir, close_fds=True, creationflags=flags,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                )
            except OSError as exc:
                if getattr(exc, "winerror", None) == 740 and IS_WINDOWS:
                    log(f"Для запуска {title} нужны права администратора — показываю запрос UAC")
                    if not _shell_execute_runas(exe, args, workdir):
                        return f"Не удалось запустить {title}: нужны права администратора."
                else:
                    raise
        else:
            return f"Не знаю, как запустить {title}."
    except Exception as exc:  # noqa: BLE001
        log(f"Ошибка запуска {title}: {exc}")
        return f"Не удалось запустить {title}."
    record_history(game.get("title", key), "launch", key)
    if is_music:
        _schedule_music_play(game, already_running=False)
        return f"Включаю музыку: {title}."
    return f"Запускаю {title}."


def close_game(key, game):
    title = game.get("title", key)
    is_music = (str(game.get("source") or "") == "music"
                or str((game.get("launch") or {}).get("after_launch") or "").lower() == "music_play")
    if psutil is None:
        return "Для закрытия игр нужна библиотека psutil."
    procs = find_game_processes(game, include_launchers=True)
    if not procs:
        if is_music:
            return f"{title} сейчас не играет."
        return f"{title} не запущена."
    pids = {p.pid for p in procs}
    names = ", ".join(sorted({(p.info.get("name") or str(p.pid)) for p in procs}))
    log(f"Закрываю {title}: процессы {names}")
    close_windows_of(pids)
    timeout = float(game.get("_close_timeout", 5))
    deadline = time.time() + timeout
    while time.time() < deadline:
        if not any(_pid_alive(pid) for pid in pids):
            break
        time.sleep(0.25)

    def kill_tree(proc):
        try:
            children = proc.children(recursive=True)
        except (psutil.NoSuchProcess, psutil.AccessDenied):
            children = []
        for child in children:
            try:
                child.kill()
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                pass
        for action in (proc.terminate, proc.kill):
            try:
                action()
                break
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue

    for proc in procs:
        try:
            if proc.is_running() and proc.status() != psutil.STATUS_ZOMBIE:
                kill_tree(proc)
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
            continue
    time.sleep(0.5)
    remaining = [pid for pid in pids if _pid_alive(pid)]
    for pid in remaining:
        try:
            kill_tree(psutil.Process(pid))
        except (psutil.NoSuchProcess, psutil.AccessDenied):
            pass
    time.sleep(0.3)
    still = [pid for pid in pids if _pid_alive(pid)]
    record_history(title, "close", key)
    if still:
        log(f"Не удалось закрыть {title}: остались процессы {', '.join(map(str, still))} "
            "(возможно, игра запущена от администратора)")
        return f"Не удалось закрыть {title}."
    if is_music:
        return f"Выключаю музыку: {title}."
    return f"Закрываю {title}."


# ----------------------------------------------------------------------------
# История запусков
# ----------------------------------------------------------------------------


def load_history():
    data = load_json(HISTORY_FILE, [])
    return data if isinstance(data, list) else []


def record_history(title, action, key=""):
    hist = load_history()
    hist.append({"title": title, "action": action, "key": key,
                 "time": datetime.now().isoformat(timespec="seconds")})
    try:
        save_json(HISTORY_FILE, hist[-500:])
    except OSError as exc:
        log(f"Не удалось сохранить историю: {exc}")


def history_summary():
    hist = [h for h in load_history() if h.get("action") == "launch"]
    if not hist:
        return "Пока ничего не запускала."
    counts = Counter(h.get("title", "?") for h in hist)
    top = ", ".join(f"{t} — {c}" for t, c in counts.most_common(3))
    recent = []
    for h in hist[-4:][::-1]:
        try:
            dt = datetime.fromisoformat(h["time"]).strftime("%d.%m %H:%M")
        except Exception:
            dt = h.get("time", "")
        recent.append(f"{h.get('title', '?')} ({dt})")
    return f"Чаще всего: {top}. Последние: " + "; ".join(recent) + "."


# ----------------------------------------------------------------------------
# Разбор и сопоставление команд
# ----------------------------------------------------------------------------

LAUNCH_VERBS = sorted(set(
    "запусти запустить запускай запускаем запускаю открой открыть открывай включи включить "
    "старт стартуй загрузи загрузить зайди зайти поиграем поиграть играть запускайте "
    "вруби врубить врубай рубанем рубани погамать погамаем погонять погоняем "
    "поставь поставить ставь".split()
))
CLOSE_VERBS = sorted(set(
    "закрой закрыть закрывай закрываем выключи выключить выруби вырубить заверши завершить "
    "убей кильни кикни выйди выходи закрывай".split()
))
FILLERS = set(
    "игру игра игры игрушку игруху пожалуйста мне давай в во на из у с к о об от до для про "
    "поиграем поиграть мы сейчас быстро плиз же ка уже эту это этот этого то короче ну а the".split()
)
WAKE_EXTRA = set()  # кодовые слова берутся только из settings["wake_words"]

SPECIAL_PHRASES = {
    "list": [
        "какие игры", "какие игры установлены", "список игр", "что установлено", "что у меня есть",
        "список установленных игр", "что есть из игр", "какие есть игры", "список",
    ],
    "running": [
        "что запущено", "что сейчас запущено", "что работает", "какая игра запущена",
        "какая игра сейчас запущена", "запущенные игры", "что открыто", "что у меня запущено",
    ],
    "history": [
        "во что я играл", "история", "статистика", "что я запускал", "во что поиграл",
        "история запусков", "во что играл",
    ],
    "categories": [
        "предложи категории", "предложи мне категории", "предложи какие нибудь категории",
        "предложи мне какие нибудь категории", "какие есть категории", "какие категории",
        "какие категории есть", "покажи категории", "список категорий", "назови категории",
        "перечисли категории", "во что мне сегодня поиграть", "во что поиграть",
        "во что мне поиграть", "во что сегодня поиграть", "не знаю во что поиграть",
        "предложи во что поиграть", "посоветуй игру", "предложи игру", "подбери игру",
        "посоветуй во что поиграть", "погамать бы во что нибудь", "хочу поиграть",
    ],
    "help": ["помощь", "что ты умеешь", "команды", "как пользоваться", "справка"],
    "rescan": ["пересканируй", "пересканируй игры", "обнови список игр", "найди игры",
               "обнови список", "пересканировать", "автопроверка игр", "автопроверка",
               "проверь игры", "проверь все игры", "проверь установленные игры",
               "найди все игры", "найди установленные игры", "просканируй игры"],
    "repeat": ["повтори", "скажи еще раз", "повтори еще раз"],
}
EXIT_PHRASES = [
    "выход", "выйди", "отключись", "выключись", "закройся", "заверши работу",
    "завершай работу", "хватит слушать", "пока", "спать", "стоп программа", "завершись",
]
# Экстренное самоуничтожение: закрыть всё, что открыто, очистить следы сеанса и выйти.
EMERGENCY_PHRASES = [
    "суицид", "суицида", "суицидся", "самоуничтожение", "самоуничтожься",
    "экстренная очистка", "экстренный выход", "экстренное завершение",
]

# Таймеры: «через час», «через 30 минут», «через полчаса», «через два часа»...
TIMER_NUMBER_WORDS = {
    "ноль": 0, "один": 1, "одна": 1, "одну": 1, "два": 2, "две": 2, "три": 3,
    "четыре": 4, "пять": 5, "шесть": 6, "семь": 7, "восемь": 8, "девять": 9,
    "десять": 10, "одиннадцать": 11, "двенадцать": 12, "тринадцать": 13,
    "четырнадцать": 14, "пятнадцать": 15, "шестнадцать": 16, "семнадцать": 17,
    "восемнадцать": 18, "девятнадцать": 19, "двадцать": 20, "тридцать": 30,
    "сорок": 40, "пятьдесят": 50, "шестьдесят": 60, "семьдесят": 70,
    "восемьдесят": 80, "девяносто": 90, "сто": 100,
}
TIMER_HOUR_TOKENS = {"час", "часа", "часов", "часик", "часика", "часок", "часочка", "ч"}
TIMER_MINUTE_TOKENS = {"минута", "минуты", "минут", "минуту", "минутку", "минуточку", "мин"}
TIMER_SECOND_TOKENS = {"секунда", "секунды", "секунд", "секунду", "секундочку", "сек"}
TIMER_GRAMMAR_WORDS = (
    ["через", "полчаса", "полчасика", "полминуты", "полтора", "полторы", "пол",
     "напомни", "напомнить", "напоминание", "напоминай", "напомню",
     "помни", "помните", "помнить",
     "таймер", "таймера", "таймеры", "таймерчик", "поставь", "поставьте",
     "заведи", "создай", "установи", "на"]
    + sorted(TIMER_NUMBER_WORDS)
    + sorted(TIMER_HOUR_TOKENS)
    + sorted(TIMER_MINUTE_TOKENS)
    + sorted(TIMER_SECOND_TOKENS)
)


def format_reminder_phrase(text):
    clean = str(text or "").strip(" \t\n.,;:!?—-–")
    if not clean:
        return "Напоминание."
    low = clean.lower()
    if low.startswith("надо "):
        return f"Вам надо {clean[5:].strip()}."
    if low.startswith("нужно "):
        return f"Вам нужно {clean[6:].strip()}."
    if low.startswith(("вам ", "тебе ", "пора ", "не забудь", "не забыть")):
        return f"Напоминание: {clean}."
    first = low.split()[0] if low.split() else ""
    if first.endswith(("ть", "ться", "ти", "чь", "чься")):
        return f"Вам надо {clean}."
    return f"Напоминание: {clean}."


def show_reminder_popup(text, duration=REMINDER_POPUP_DURATION_SEC):
    """Показывает всплывающее окно напоминания в правом верхнем углу экрана."""
    if os.environ.get("VOICE_GAMES_NO_POPUP"):
        return False
    text = str(text or "").strip()
    if not text:
        return False
    script = REMINDER_POPUP_SCRIPT
    if not script.is_file():
        log("Окно напоминания: не найден reminder_popup.py")
        return False
    python = Path(sys.executable)
    if IS_WINDOWS:
        pythonw = python.with_name("pythonw.exe")
        if pythonw.is_file():
            python = pythonw
    try:
        subprocess.Popen(
            [str(python), str(script), "--text", text,
             "--duration", str(float(duration or REMINDER_POPUP_DURATION_SEC))],
            cwd=str(BASE_DIR),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            creationflags=CREATE_NO_WINDOW if IS_WINDOWS else 0,
        )
    except Exception as exc:  # noqa: BLE001
        log(f"Окно напоминания: не удалось показать — {exc}")
        return False
    return True


def _ru_plural(n, one, few, many):
    n = abs(int(round(float(n))))
    if n % 10 == 1 and n % 100 != 11:
        return one
    if 2 <= n % 10 <= 4 and not (12 <= n % 100 <= 14):
        return few
    return many


def format_delay_ru(seconds):
    total = max(0, int(round(float(seconds))))
    hours, rem = divmod(total, 3600)
    minutes, secs = divmod(rem, 60)
    parts = []
    if hours:
        parts.append(f"{hours} {_ru_plural(hours, 'час', 'часа', 'часов')}")
    if minutes:
        parts.append(f"{minutes} {_ru_plural(minutes, 'минуту', 'минуты', 'минут')}")
    if secs and not hours:
        parts.append(f"{secs} {_ru_plural(secs, 'секунду', 'секунды', 'секунд')}")
    return " ".join(parts) or "0 секунд"


def extract_timer_delay(tokens, keyword="через"):
    """Ищет «<keyword> <время>» (по умолчанию «через <время>») и возвращает (секунды, остальные_токены, фрагмент) или None."""
    tokens = list(tokens or [])
    keyword = normalize_text(str(keyword or "через")).strip() or "через"
    for start, word in enumerate(tokens):
        if word != keyword:
            continue
        i = start + 1
        total = 0.0
        consumed = False
        while i < len(tokens):
            tok = tokens[i]
            if tok in ("и",) and consumed and i + 1 < len(tokens):
                i += 1
                continue
            if tok in ("полчаса", "полчасика"):
                total += 1800
                i += 1
                consumed = True
                continue
            if tok == "полминуты":
                total += 30
                i += 1
                consumed = True
                continue
            if tok == "пол" and i + 1 < len(tokens):
                nxt = tokens[i + 1]
                if nxt in TIMER_HOUR_TOKENS:
                    total += 1800
                    i += 2
                    consumed = True
                    continue
                if nxt in TIMER_MINUTE_TOKENS:
                    total += 30
                    i += 2
                    consumed = True
                    continue
            if tok in ("полтора", "полторы", "полутора") and i + 1 < len(tokens):
                nxt = tokens[i + 1]
                if nxt in TIMER_HOUR_TOKENS:
                    total += 5400
                    i += 2
                    consumed = True
                    continue
                if nxt in TIMER_MINUTE_TOKENS:
                    total += 90
                    i += 2
                    consumed = True
                    continue
                if nxt in TIMER_SECOND_TOKENS:
                    total += 1.5
                    i += 2
                    consumed = True
                    continue
                break
            j = i
            num = None
            while j < len(tokens):
                w = tokens[j]
                if w.isdigit():
                    if num is None:
                        num = int(w)
                        j += 1
                        continue
                    break
                if w in TIMER_NUMBER_WORDS:
                    val = TIMER_NUMBER_WORDS[w]
                    num = val if num is None else num + val
                    j += 1
                    continue
                break
            if num is not None:
                if j < len(tokens) and tokens[j] in TIMER_HOUR_TOKENS:
                    total += num * 3600
                    i = j + 1
                    consumed = True
                    continue
                if j < len(tokens) and tokens[j] in TIMER_MINUTE_TOKENS:
                    total += num * 60
                    i = j + 1
                    consumed = True
                    continue
                if j < len(tokens) and tokens[j] in TIMER_SECOND_TOKENS:
                    total += num
                    i = j + 1
                    consumed = True
                    continue
                break
            if tok in TIMER_HOUR_TOKENS:
                total += 3600
                i += 1
                consumed = True
                continue
            if tok in TIMER_MINUTE_TOKENS:
                total += 60
                i += 1
                consumed = True
                continue
            if tok in TIMER_SECOND_TOKENS:
                total += 1
                i += 1
                consumed = True
                continue
            break
        if consumed and total > 0:
            remaining = tokens[:start] + tokens[i:]
            return float(total), remaining, " ".join(tokens[start:i])
    return None


def phrase_in(tokens, phrase):
    p = normalize_text(phrase).split()
    if not p or len(p) > len(tokens):
        return False
    n = len(p)
    for i in range(len(tokens) - n + 1):
        if tokens[i:i + n] == p:
            return True
    return False


# «Запусти мне какую-нибудь игру» / «запусти что-нибудь» — выбрать игру наугад.
ANY_GAME_EXACT = {
    "какую нибудь", "какую либо", "какую то", "какую нить", "случайную", "рандомную",
    "рандом", "любую", "что нибудь", "что то", "хоть что нибудь", "первую попавшуюся",
    "наугад", "игру", "игрушку", "во что нибудь", "без разницы", "не важно какую",
    "что нибудь простое", "что нибудь легкое", "любую на выбор",
}
ANY_GAME_PARTS = (
    "какую нибудь", "какую либо", "какую то", "какую нить", "случайную игру",
    "рандомную игру", "любую игру", "первую попавшуюся", "наугад", "во что нибудь",
    "хоть что нибудь", "что нибудь из игр", "любую из",
)

# «Включи музыку» / «поставь что-нибудь послушать» — запустить музыкальную программу по умолчанию.
MUSIC_GENERIC_QUERIES = {
    "музыка", "музыку", "музыки", "музыкой", "музыке", "музон", "музло", "музла",
    "песню", "песни", "песенку", "плеер", "плейлист",
    "послушать музыку", "музыку послушать", "что нибудь послушать", "что нибудь из музыки",
    "какую нибудь музыку", "какую нибудь песню", "любую музыку", "всякую музыку",
}

# Управление воспроизведением: пауза, продолжить, следующий / предыдущий трек.
MUSIC_CONTROL_PHRASES = {
    "pause": (
        "поставь музыку на паузу", "поставить музыку на паузу", "музыку на паузу",
        "музыка на паузу", "поставь на паузу", "поставить на паузу", "на паузу",
        "поставь паузу", "сделай паузу", "приостанови музыку", "приостановить музыку",
        "приостанови", "останови музыку", "остановить музыку", "стоп музыку", "стоп музыка",
        "пауза", "паузу", "запаузи", "запаузь", "pause",
    ),
    "play": (
        "продолжи музыку", "продолжить музыку", "возобнови музыку", "возобновить музыку",
        "продолжи воспроизведение", "возобнови воспроизведение", "сними с паузы",
        "снять с паузы", "плей", "play",
    ),
    "next": (
        "включи следующий трек", "включи следующую песню", "включи следующий",
        "включи следующую", "поставь следующий трек", "поставь следующую песню",
        "следующий трек", "следующую песню", "следующая песня", "следующий", "след трек",
        "переключи на следующий", "переключи на следующую", "переключи следующий",
        "переключи следующую", "переключи трек", "переключи песню", "дальше трек",
        "трек дальше", "дальше песню", "пропусти трек", "пропустить трек", "листни трек",
        "некст", "next",
    ),
    "prev": (
        "включи прошлый трек", "включи предыдущий трек", "включи прошлую песню",
        "включи предыдущую песню", "включи прошлый", "включи предыдущий",
        "поставь прошлый трек", "поставь предыдущий трек", "предыдущий трек",
        "предыдущую песню", "предыдущая песня", "предыдущий", "пред трек", "прошлый трек",
        "прошлую песню", "прошлая песня", "прошлый", "верни трек", "верни песню",
        "верни предыдущий", "переключи на прошлый", "переключи на предыдущий",
        "переключи прошлый", "переключи предыдущий", "переключи назад", "назад трек",
        "трек назад", "назад песню", "прев", "prev", "previous",
    ),
}


def _alias_score(query, alias):
    if not query or not alias:
        return 0.0
    if query == alias:
        return 100.0
    if len(alias) >= 4 and (
        query.startswith(alias + " ") or query.endswith(" " + alias) or f" {alias} " in f" {query} "
    ):
        return 88.0 + 8.0 * len(alias) / max(len(query), 1)
    qt = query.split()
    at = alias.split()
    if at and all(t in qt for t in at) and (len(at) > 1 or len(at[0]) >= 4):
        return 80.0 + 6.0 * len(at) / max(len(qt), 1)
    if at and len(qt) >= len(at) and len(query) >= 3:
        ratios = []
        for t in at:
            best = max(SequenceMatcher(None, t, u).ratio() for u in qt)
            ratios.append(best)
        min_len_ok = len(at) > 1 or len(at[0]) >= 4
        if min_len_ok and min(ratios) >= 0.75:
            return 70.0 + 8.0 * (sum(ratios) / len(ratios))
    spaced = SequenceMatcher(None, query, alias).ratio() * 74.0
    compact_q = query.replace(" ", "")
    compact_a = alias.replace(" ", "")
    if len(compact_q) >= 3 and len(compact_a) >= 4:
        rc = SequenceMatcher(None, compact_q, compact_a).ratio()
        if rc >= 0.88:
            compact_score = 82.0 + 8.0 * rc
        elif rc >= 0.78:
            compact_score = 68.0 + 10.0 * rc
        elif rc >= 0.72:
            compact_score = 62.0 + 8.0 * rc
        else:
            compact_score = rc * 74.0
    else:
        compact_score = 0.0
    return max(spaced, compact_score)


VOWELS_RU = set("аеёиоуыэюя")
_VOICELESS = str.maketrans({"б": "п", "д": "т", "в": "ф", "г": "к", "ж": "ш", "з": "с"})


def _phon_key(text):
    """Упрощённый фонетический ключ: гласные → 'а', звонкие → глухие, повторы схлопнуты."""
    s = normalize_text(text)
    if not s:
        return "", 0
    if LAT_RE.search(s):
        s = translit_title(s)
    chars = []
    nvow = 0
    for ch in s:
        if ch in VOWELS_RU:
            nvow += 1
            chars.append("а")
        elif ch.isalpha() and ch not in "ьъ":
            chars.append(ch.translate(_VOICELESS))
    out = []
    for ch in chars:
        if not out or out[-1] != ch:
            out.append(ch)
    return "".join(out), nvow


def _phon_variants(key):
    out = {key}
    pos = key.find("тл")
    while pos != -1:
        out.add(key[:pos + 1] + "п" + key[pos + 1:])
        pos = key.find("тл", pos + 1)
    return out


def _is_subseq(short, long_):
    it = iter(long_)
    return all(ch in it for ch in short)


def _phon_score(query, alias):
    """Ловит ошибки ASR вроде «до блок»/«дыдлэк» → «дедлок», не трогая чужие слова."""
    qk, qv = _phon_key(query)
    ak, av = _phon_key(alias)
    if len(qk) < 5 or len(ak) < 5:
        return 0.0
    variants = _phon_variants(ak)
    cands = [(qk, qv)]
    if len(normalize_text(query).split()) > 1 and qk.endswith("а"):
        cands.append((qk[:-1], qv - 1))
    for cq, cv in cands:
        if len(cq) < 5 or cv != av:
            continue
        if cq in variants:
            return 1.0
        for v in variants:
            if len(v) - len(cq) == 1 and cq[0] == v[0] and _is_subseq(cq, v):
                return 0.9
    return 0.0


def game_score(query, key, game):
    best = 0.0
    best_alias = ""
    for alias in all_aliases(key, game):
        na = normalize_text(alias)
        s = _alias_score(query, na)
        ph = _phon_score(query, na)
        if ph:
            s = max(s, 84.0 * ph)
        if s > best:
            best = s
            best_alias = na
    return best, best_alias


def match_game(query, games):
    q = normalize_text(query)
    if not q:
        return None, 0.0, []
    tokens = q.split()
    variants = [q]
    if len(tokens) > 2:
        variants.append(" ".join(tokens[1:]))
        variants.append(" ".join(tokens[:-1]))
    scored = []
    for key, game in games.items():
        best_score, best_alias = 0.0, ""
        for variant in variants:
            score, alias = game_score(variant, key, game)
            if score > best_score:
                best_score, best_alias = score, alias
        scored.append({
            "key": key, "game": game, "score": best_score, "alias": best_alias,
            "title": game.get("title", key),
        })
    scored.sort(key=lambda c: (
        -c["score"],
        abs(len(c["alias"]) - len(q)),
        not c["game"].get("installed", True),
        len(c["title"]),
    ))
    if not scored:
        return None, 0.0, []
    top = scored[0]
    if top["score"] < 66.0:
        return None, top["score"], scored[:3]
    return top, top["score"], scored[1:4]


class CommandProcessor:
    TIMER_WARN_SEC = 60.0

    def __init__(self, data, dry_run=False, speaker=None):
        self.data = data
        self.settings = data["settings"]
        self.games = data["games"]
        self.dry_run = dry_run
        self.speaker = speaker
        self.stop_requested = False
        self.emergency_requested = False
        self._timers = []
        self._timer_lock = threading.Lock()
        self._timer_thread = None
        self._timer_stop = None
        self._timers_restored = False
        self._session_file_snapshots = snapshot_session_files()
        self._launcher_names = _session_launcher_names(self.games)
        self._initial_launcher_pids = set(_processes_by_names(self._launcher_names).keys())
        self._ollama_started = False
        self.last_response = ""
        self.extra_runtime = {}
        self.gigaam = None
        self.llm = None
        self.llm_enabled = False
        self._llm_failed_until = 0.0
        self._title_to_key = {}
        self._llm_hints_cache = {}
        self._last_query_raw = ""
        self._last_query = ""
        self._last_action = None
        self._awake_until = 0.0
        self._awake_ctx = False
        self._wake_refine_skip_until = 0.0
        self._pending_reminder = None
        self._followup_nosleep = False
        self._pending_categories = []
        self._pending_categories_until = 0.0
        self.activities = self._activities_data(data)
        self.apps = data.get("apps") if isinstance(data, dict) else None
        self._activity_sessions = {}
        self._watch_file = False
        self._watch_mtime = None
        self._watch_checked = 0.0
        self._refresh_lookup()

    @staticmethod
    def _activities_data(data):
        raw = data.get("activities") if isinstance(data, dict) else None
        if not isinstance(raw, dict) or not raw:
            return default_activities()
        out = {}
        for aid, a in raw.items():
            if not isinstance(a, dict):
                continue
            act_title = str(a.get("title") or aid).strip() or str(aid)
            aliases = [str(x).strip() for x in (a.get("aliases") or []) if str(x).strip()]
            apps = [str(x).strip() for x in (a.get("apps") or []) if str(x).strip()]
            out[str(aid)] = {
                "title": act_title,
                "aliases": aliases,
                "apps": apps,
                "close_games": bool(a.get("close_games")),
                "play_music": bool(a.get("play_music")),
            }
        if not out:
            return default_activities()
        return out

    def _activity_map(self):
        return self.activities if isinstance(self.activities, dict) else {}

    def _activity_catalog(self):
        custom = self.apps if isinstance(self.apps, dict) else {}
        try:
            return build_app_catalog(custom)
        except Exception as exc:  # noqa: BLE001
            log(f"Не удалось построить каталог программ: {exc}")
            return {}

    def _refresh_lookup(self):
        self._title_to_key = {}
        self._llm_hints_cache = {}
        self._speech_map = {}
        for key, game in self.games.items():
            title = game.get("title", key)
            if title:
                self._title_to_key.setdefault(normalize_text(title), key)
                self._speech_map[title] = speech_title(key, title)
            aliases = manual_aliases_for(key, title)
            if aliases:
                self._llm_hints_cache[title] = aliases[:4]

    # -- горячая перезагрузка settings/games из games.json --------------------

    @staticmethod
    def _games_file_mtime():
        try:
            return GAMES_FILE.stat().st_mtime
        except OSError:
            return None

    def enable_file_watch(self):
        self._watch_file = True
        self._watch_mtime = self._games_file_mtime()
        self._watch_checked = 0.0

    def reload_if_changed(self, force=False):
        """Перечитывает games.json, если файл изменился (кодовые слова, алиасы, громкость)."""
        if not self._watch_file and not force:
            return False
        now = time.time()
        if not force and now - self._watch_checked < 0.5:
            return False
        self._watch_checked = now
        mtime = self._games_file_mtime()
        if mtime is None or (not force and mtime == self._watch_mtime):
            return False
        self._watch_mtime = mtime
        try:
            fresh = load_games_file(create=False)
        except (SystemExit, OSError, ValueError) as exc:
            log(f"Не удалось перечитать games.json: {exc}")
            return False
        if not fresh:
            return False
        fresh_games = fresh.get("games")
        if isinstance(fresh_games, dict):
            self.games.clear()
            self.games.update(fresh_games)
        fresh_settings = fresh.get("settings")
        if isinstance(fresh_settings, dict):
            self.settings.clear()
            self.settings.update(fresh_settings)
        fresh_acts = fresh.get("activities")
        if isinstance(fresh_acts, dict):
            self.activities = self._activities_data(fresh)
            self.data["activities"] = dict(self.activities)
        fresh_apps = fresh.get("apps")
        if isinstance(fresh_apps, dict):
            self.apps = fresh_apps
            self.data["apps"] = fresh_apps
        self._refresh_lookup()
        _apply_volume_to_speaker(self.speaker, self.settings.get("tts_volume", 1.0))
        try:
            out_device = resolve_output_device(self.settings)
            _apply_output_device_to_speaker(self.speaker, out_device)
        except Exception as exc:  # noqa: BLE001
            log(f"Не удалось применить устройство вывода: {exc}")
        wake = ", ".join(str(w) for w in (self.settings.get("wake_words") or []) if str(w).strip()) or "нет"
        log(f"games.json перечитан: игр {len(self.games)}, кодовые слова: {wake}, громкость {int(round(float(self.settings.get('tts_volume', 1.0) or 0) * 100))}%")
        return True

    def speakable(self, text):
        """Готовит текст для озвучки: заменяет названия игр на русское произношение."""
        out = str(text or "")
        if not out:
            return out
        for title in sorted(self._speech_map, key=len, reverse=True):
            if title in out:
                out = out.replace(title, self._speech_map[title])
        if LAT_RE.search(out):
            out = re.sub(r"[A-Za-z][A-Za-z0-9'\-]*",
                         lambda m: translit_word(m.group(0)), out)
        return out

    def _key_by_title(self, title):
        if not title:
            return None
        key = self._title_to_key.get(normalize_text(title))
        if key:
            return key
        for k, g in self.games.items():
            if normalize_text(g.get("title", k)) == normalize_text(title):
                return k
        return None

    # -- helpers -------------------------------------------------------------

    def installed_games(self):
        return {k: g for k, g in self.games.items() if g.get("installed", True)}

    def running_games(self):
        out = []
        for key, game in self.games.items():
            if game.get("installed") is False:
                continue
            if self._procs_for(key, game):
                out.append((key, game))
        return out

    def _procs_for(self, key, game):
        if self.dry_run and key in self.extra_runtime:
            return [object()]
        return find_game_processes(game)

    def _find_key(self, game_or_key):
        if isinstance(game_or_key, dict):
            for k, g in self.games.items():
                if g is game_or_key:
                    return k
            return game_or_key.get("title", "?")
        return game_or_key

    # -- response ------------------------------------------------------------

    def respond(self, text, speak_text=None):
        gender = resolve_speech_gender(self.settings)
        text = apply_speech_gender(text, gender)
        self.last_response = text
        log(f"Ответ: {text}")
        if self.speaker is not None:
            raw = speak_text if speak_text is not None else text
            if raw:
                raw = apply_speech_gender(raw, gender)
                self.speaker.say(self.speakable(raw))
        return text

    # -- commands ------------------------------------------------------------

    def list_games_text(self):
        installed = sorted((g.get("title", k) for k, g in self.games.items() if g.get("installed", True)),
                           key=str.lower)
        missing = sorted((g.get("title", k) for k, g in self.games.items() if g.get("installed") is False),
                         key=str.lower)
        if not installed and not missing:
            return "Игры не найдены."
        parts = []
        if installed:
            parts.append(f"Установлено игр: {len(installed)}. " + ", ".join(installed) + ".")
        if missing:
            parts.append("Не установлено: " + ", ".join(missing) + ".")
        return " ".join(parts)

    def running_games_text(self):
        running = self.running_games()
        if not running:
            return "Ничего не запущено."
        return "Запущено: " + ", ".join(g.get("title", k) for k, g in running) + "."

    def help_text(self):
        return ("Команды: запусти <игра>, закрой <игра>, запусти <игра> через час, "
                "напомни через час <что сделать>, какие игры, что запущено, "
                "включи Яндекс Музыку, пауза, продолжи музыку, "
                "следующий трек, предыдущий трек, предложи категории, во что поиграть, "
                "во что я играл, выход (или экстренно «суицид» — закрыть всё и выйти). "
                "Активности: давай работать / рисовать / писать / учиться / отдыхать — "
                "открыть нужные программы и закрыть игры; «заверши <деятельность>» — закрыть эти программы.")

    # -- категории и подбор игр ---------------------------------------------

    def _all_category_names(self):
        return category_names_for_games(self.games)

    def available_categories(self):
        return available_categories(self.games)

    def _category_from_tokens(self, tokens):
        if not tokens:
            return None
        return category_match_text(" ".join(tokens), extra_categories=self._all_category_names())

    def _is_categories_request(self, tokens):
        text = " ".join(tokens)
        if not text:
            return False
        if re.search(r"\bво что\b.*\bпоиграть\b", text):
            return True
        if re.search(
            r"\b(предложи|предлагай|покажи|назови|перечисли|какие|какая|какой|список|"
            r"выбери|подбери|посоветуй|давай)\b.*\bкатегор",
            text,
        ):
            return True
        if "категор" in text and any(
            w in tokens for w in ("предложи", "предлагай", "покажи", "назови", "перечисли",
                                  "какие", "какая", "какой", "список", "выбери", "подбери",
                                  "посоветуй", "есть")
        ):
            return True
        if text in (
            "хочу поиграть", "хочу во что нибудь поиграть", "посоветуй игру",
            "предложи игру", "подбери игру", "посоветуй во что поиграть",
            "погамать бы во что нибудь", "предложи пару игр", "предложи игры",
        ):
            return True
        return False

    @staticmethod
    def _category_preference_like(tokens, pending=None):
        if not tokens:
            return False
        choice_words = {
            "давай", "давайка", "хочу", "хочется", "сыграем", "поиграем", "поиграть",
            "играть", "погамать", "погамаем", "выбери", "выбираю", "беру", "предложи",
            "посоветуй", "подбери", "категория", "категорию", "категории", "категорий",
            "из", "во", "в", "на", "сегодня", "мне", "нам", "бы", "ну", "а", "и", "или",
            "пожалуйста", "эту", "этой",
        }
        if any(t in choice_words for t in tokens):
            return True
        if pending:
            return True
        return len(tokens) <= 3

    @staticmethod
    def _ordinal_index(tokens):
        stems = [
            ("перв", 0), ("втор", 1), ("трет", 2), ("четверт", 3),
            ("пятую", 4), ("пятой", 4), ("пятая", 4), ("шестую", 5), ("шестой", 5),
            ("шестая", 5), ("седьм", 6), ("восьм", 7), ("девят", 8), ("десят", 9),
        ]
        for tok in tokens:
            for stem, idx in stems:
                if tok.startswith(stem):
                    return idx
            if tok.isdigit():
                try:
                    return int(tok) - 1
                except ValueError:
                    pass
        return None

    def _categories_question(self, cats=None):
        cats = list(cats or self.available_categories())
        if not cats:
            return "Пока нет ни одной категории с установленными играми."
        return "Какую категорию выбрать: " + ", ".join(cats) + "?"

    def _categories_prompt(self):
        cats = self.available_categories()
        if not cats:
            return self.respond(
                "Категории пока не настроены ни для одной установленной игры. "
                "Откройте окно программы и отметьте категории в редакторе игры."
            )
        self._pending_categories = list(cats)
        self._pending_categories_until = time.time() + 180.0
        text = ("Есть категории: " + ", ".join(cats)
                + ". Выбери категорию — подберу пару игр под настроение.")
        spoken = cats if len(cats) <= 10 else cats[:10] + ["и другие"]
        speak = "Есть категории: " + ", ".join(spoken) + ". Выбери категорию."
        return self.respond(text, speak_text=speak)

    def _recommend_for_category(self, cat):
        cat = normalize_category_name(cat)
        known = self._all_category_names()
        for name in known:
            if normalize_text(name) == normalize_text(cat):
                cat = name
                break
        candidates = [
            (key, game) for key, game in self.games.items()
            if isinstance(game, dict) and game.get("installed", True) is not False
            and cat in get_game_categories(game)
        ]
        if not candidates:
            return self.respond(f"В категории «{cat}» пока нет установленных игр.")
        recent = []
        for h in reversed(load_history()):
            if h.get("action") == "launch":
                nt = normalize_text(h.get("title", ""))
                if nt and nt not in recent:
                    recent.append(nt)
                if len(recent) >= 4:
                    break
        fresh = [(k, g) for k, g in candidates
                 if normalize_text(g.get("title", k)) not in recent]
        pool = list(fresh or candidates)
        random.shuffle(pool)
        picks = pool[:min(2, len(pool))]
        if len(picks) < 2 and len(candidates) >= 2:
            picked_keys = {k for k, _g in picks}
            for item in candidates:
                if item[0] not in picked_keys:
                    picks.append(item)
                    break
        titles = [str(g.get("title", k)) for k, g in picks]
        if len(titles) == 1:
            text = f"Из категории «{cat}» под настроение советую: {titles[0]}."
        else:
            text = f"Из категории «{cat}» под настроение советую: {titles[0]} или {titles[1]}."
        self._pending_categories = []
        self._pending_categories_until = 0.0
        return self.respond(text)

    def _maybe_category_request(self, tokens):
        pending = list(self._pending_categories) if time.time() < self._pending_categories_until else []
        if not pending and self._pending_categories_until:
            self._pending_categories = []
            self._pending_categories_until = 0.0
        cat = self._category_from_tokens(tokens)
        if cat and self._category_preference_like(tokens, pending):
            return self._recommend_for_category(cat)
        if pending:
            idx = self._ordinal_index(tokens)
            if idx is not None and 0 <= idx < len(pending):
                return self._recommend_for_category(pending[idx])
        if self._is_categories_request(tokens):
            return self._categories_prompt()
        if pending:
            text = " ".join(tokens)
            if "категор" in text and any(w in tokens for w in ("эту", "это", "какую", "какой", "выбери")):
                return self.respond(self._categories_question(pending))
        return None

    def do_launch(self, key, game):
        self._last_action = "launch"
        is_music = (str(game.get("source") or "") == "music"
                    or str((game.get("launch") or {}).get("after_launch") or "").lower() == "music_play")
        if self.dry_run:
            if game.get("installed") is False:
                if is_music:
                    return f"[dry-run] Программа {game.get('title')} не установлена на этом компьютере."
                return f"[dry-run] Игра {game.get('title')} не установлена на этом компьютере."
            self.extra_runtime[key] = True
            if is_music:
                return f"[dry-run] Включаю музыку: {game.get('title')}."
            return f"[dry-run] Запускаю игру {game.get('title')}."
        saved = game.get("_close_timeout")
        game["_close_timeout"] = self.settings.get("close_timeout_sec", 5)
        try:
            return launch_game(key, game)
        finally:
            if saved is None:
                game.pop("_close_timeout", None)
            else:
                game["_close_timeout"] = saved

    def do_close(self, key, game):
        self._last_action = "close"
        is_music = (str(game.get("source") or "") == "music"
                    or str((game.get("launch") or {}).get("after_launch") or "").lower() == "music_play")
        if self.dry_run:
            procs = self._procs_for(key, game)
            if not procs:
                if is_music:
                    return f"[dry-run] {game.get('title')} сейчас не играет."
                return f"[dry-run] Игра {game.get('title')} сейчас не запущена."
            self.extra_runtime.pop(key, None)
            if is_music:
                return f"[dry-run] Выключаю музыку: {game.get('title')}."
            return f"[dry-run] Закрываю игру {game.get('title')}."
        saved = game.get("_close_timeout")
        game["_close_timeout"] = self.settings.get("close_timeout_sec", 5)
        try:
            return close_game(key, game)
        finally:
            if saved is None:
                game.pop("_close_timeout", None)
            else:
                game["_close_timeout"] = saved

    def close_all(self):
        running = self.running_games()
        if not running:
            return "Ничего не запущено."
        messages = [self.do_close(key, game) for key, game in running]
        return " ".join(messages)

    # -- случайная игра: «запусти мне какую-нибудь игру» ----------------------

    @staticmethod
    def _is_any_game_query(query, query_raw=""):
        q = normalize_text(query)
        if q and q in ANY_GAME_EXACT:
            return True
        raw = f" {normalize_text(query_raw)} "
        if not raw.strip():
            return False
        return any(f" {part} " in raw for part in ANY_GAME_PARTS)

    def _launch_any_game(self):
        installed = [(key, game) for key, game in self.games.items()
                     if game.get("installed", True) and isinstance(game, dict)
                     and str(game.get("source") or "") != "music"
                     and str((game.get("launch") or {}).get("after_launch") or "").lower() != "music_play"]
        if not installed:
            return "Не нашла установленных игр — список пуст."
        running_names = set()
        if psutil is not None:
            try:
                for proc in psutil.process_iter(["name"]):
                    name = str((proc.info or {}).get("name") or "").lower()
                    if name:
                        running_names.add(name)
            except Exception:  # noqa: BLE001
                running_names = set()
        running_keys = {
            key for key, flag in self.extra_runtime.items() if flag
        } if self.dry_run else set()

        def is_running(key, game):
            if key in running_keys:
                return True
            names = {str(n).lower() for n in (game.get("processes") or []) if n}
            return bool(names & running_names)

        candidates = [(key, game) for key, game in installed if not is_running(key, game)]
        if not candidates:
            candidates = installed
        key, game = random.choice(candidates)
        title = game.get("title", key)
        log(f"Случайный выбор игры: {title}")
        return self.do_launch(key, game)

    # -- музыка: «включи Яндекс Музыку» / «включи музыку» ---------------------

    @staticmethod
    def _is_any_music_query(query, query_raw=""):
        q = normalize_text(query)
        if q in MUSIC_GENERIC_QUERIES:
            return True
        raw = normalize_text(query_raw)
        return raw in MUSIC_GENERIC_QUERIES

    def _music_apps(self):
        apps = []
        for key, game in self.games.items():
            if not isinstance(game, dict):
                continue
            launch = game.get("launch") or {}
            is_music = (str(game.get("source") or "") == "music"
                        or str(launch.get("after_launch") or "").lower() == "music_play")
            if not is_music or game.get("installed") is False:
                continue
            apps.append((key, game))

        def rank(item):
            key, game = item
            target = str((game.get("launch") or {}).get("target") or "").lower()
            key_low = str(key).lower()
            priority = 100 if ("yandex" in target or "яндекс" in target or "yandex" in key_low) else 0
            return (-priority, str(game.get("title") or key).lower())

        apps.sort(key=rank)
        return apps

    def _launch_music_default(self):
        apps = self._music_apps()
        if not apps:
            return "Не нашла музыкальную программу — установите Яндекс Музыку или другую."
        key, game = apps[0]
        return self.do_launch(key, game)

    def _close_music_default(self):
        apps = self._music_apps()
        running = [(key, game) for key, game in apps if self._procs_for(key, game)]
        if not running:
            return "Музыка сейчас не играет."
        key, game = running[0]
        return self.do_close(key, game)

    def _running_music_apps(self):
        running = []
        for key, game in self._music_apps():
            if self._procs_for(key, game):
                running.append((key, game))
        return running

    @staticmethod
    def _music_control_intent(tokens):
        for action in ("pause", "play", "next", "prev"):
            for phrase in MUSIC_CONTROL_PHRASES[action]:
                if phrase_in(tokens, phrase):
                    return action
        return None

    def _music_control(self, action):
        """Пауза / продолжить / следующий / предыдущий трек — через медиасессию Windows (SMTC)."""
        running = self._running_music_apps()
        if not running:
            if action == "play":
                return self._launch_music_default()
            return "Музыка сейчас не играет."
        if self.dry_run:
            labels = {
                "pause": "Ставлю музыку на паузу.",
                "play": "Продолжаю музыку.",
                "next": "Включаю следующий трек.",
                "prev": "Включаю предыдущий трек.",
            }
            return "[dry-run] " + labels.get(action, "Управляю музыкой.")
        _key, game = running[0]
        launch = game.get("launch") or {}
        match = str(launch.get("smtc_match") or "")
        res = _music_smtc_action(match, action, 0.0)
        if action == "pause":
            if res.startswith("PAUSED") and "Paused" in res:
                return "Ставлю музыку на паузу."
            if res.startswith("NOT_PLAYING"):
                if "Paused" in res:
                    return "Музыка уже на паузе."
                return "Музыка сейчас не играет."
            if res == "NO_SESSION":
                return "Музыка сейчас не играет."
            return "Не удалось поставить музыку на паузу."
        if action == "play":
            if res == "STARTED":
                return "Продолжаю музыку."
            if res == "PLAYING":
                return "Музыка уже играет."
            if res == "NO_SESSION":
                return self._launch_music_default()
            return "Не удалось включить музыку."
        if action == "next":
            if res.startswith("NEXT_OK"):
                return "Включаю следующий трек."
            if res == "NO_SESSION":
                return "Музыка сейчас не играет."
            return "Не удалось переключить трек."
        if action == "prev":
            if res.startswith("NEXT_OK"):
                return "Включаю предыдущий трек."
            if res == "NO_SESSION":
                return "Музыка сейчас не играет."
            return "Не удалось переключить трек."
        return "Не поняла команду."

    # -- NLU: кодовое слово, интенты, LLM, GigaAM -----------------------------

    def _wake_words_norm(self):
        return [normalize_text(w) for w in (self.settings.get("wake_words") or []) if normalize_text(w)]

    @staticmethod
    def _wake_score(text, wake):
        if not text or not wake:
            return 0.0
        if text == wake:
            return 1.0
        max_diff = 3 if len(wake) >= 6 else 2
        if len(wake) < 4 or abs(len(text) - len(wake)) > max_diff:
            return 0.0
        ratio = SequenceMatcher(None, text, wake).ratio()
        return ratio if ratio >= 0.65 else 0.0

    def _wake_prefix_len(self, tokens):
        """Длина кодового слова в начале фразы (0 — кодового слова нет).

        Понимает варианты распознавания («жарвис», «дарвис», «джарвиз», «джар»), склейку
        «джар вис» и слова-обращения перед ним («эй», «слушай», «окей»).
        """
        wake_words = self._wake_words_norm()
        if not wake_words or not tokens:
            return 0
        noise = ("эй", "слушай", "окей", "ок", "хэй", "хей", "а", "ну", "алло",
                 "пожалуйста", "привет", "и", "о", "об", "в", "во", "э", "эм", "м",
                 "вот", "да", "так", "хм", "мм", "ой", "ох")
        i = 0
        while i < len(tokens) and i < 2 and tokens[i] in noise:
            i += 1
        if i >= len(tokens):
            return 0
        for wake in wake_words:
            single = self._wake_score(tokens[i], wake)
            joined_score = 0.0
            if i + 1 < len(tokens):
                joined = tokens[i] + tokens[i + 1]
                joined_score = self._wake_score(joined, wake)
            if joined_score >= 0.82 and joined_score > single:
                return i + 2
            if single > 0:
                return i + 1
        return 0

    def _strip_wake_tokens(self, tokens):
        tokens = list(tokens)
        n = self._wake_prefix_len(tokens)
        if n <= 0:
            return tokens, False
        rest = tokens[n:]
        while rest:
            more = self._wake_prefix_len(rest)
            if more <= 0:
                break
            rest = rest[more:]
        while rest and rest[0] in ("эй", "слушай", "пожалуйста", "окей", "ок"):
            rest = rest[1:]
        return rest, True

    def _in_awake_window(self):
        if self._awake_ctx:
            return True
        return self._awake_until > time.time()

    def _set_awake(self, reason):
        sec = float(self.settings.get("standby_awake_sec", 30) or 30)
        self._awake_until = time.time() + max(1.0, sec)
        log(f"Просыпаюсь ({reason}) — слушаю команду")

    def _after_command_sleep(self):
        self._pending_reminder = None
        self._followup_nosleep = False
        if self._awake_until:
            self._awake_until = 0.0
            if self.settings.get("standby_mode", True):
                log("Команда выполнена — режим ожидания")

    def _finish_response_sleep(self):
        if self._followup_nosleep:
            self._followup_nosleep = False
            sec = float(self.settings.get("standby_awake_sec", 30) or 30)
            self._awake_until = max(self._awake_until, time.time() + max(1.0, sec))
            return
        self._after_command_sleep()

    def _has_command_keyword(self, tokens):
        checked = 0
        for tok in tokens:
            if tok in ("эй", "слушай", "пожалуйста", "давай", "ну", "а"):
                continue
            if self._classify_verb(tok):
                return True
            checked += 1
            if checked >= 3:
                break
        return self._is_activity_tokens(tokens)

    def _standby_gate(self, tokens):
        """Режим ожидания: пока не услышим кодовое слово — фраза игнорируется."""
        if self._is_emergency_tokens(tokens):
            return True
        wake_present = self._wake_prefix_len(tokens) > 0
        if self.settings.get("standby_mode", True):
            now = time.time()
            if self._awake_until:
                if now < self._awake_until:
                    sec = float(self.settings.get("standby_awake_sec", 30) or 30)
                    self._awake_until = now + max(1.0, sec)
                    return True
                self._awake_until = 0.0
                self._pending_reminder = None
                self._followup_nosleep = False
                log("Время ожидания вышло — режим ожидания")
            if wake_present:
                self._set_awake("кодовое слово")
                return True
            if (self.settings.get("standby_wake_on_command", False)
                    and not self.settings.get("require_wake_word")
                    and self._has_command_keyword(tokens)):
                self._set_awake("команда")
                return True
            return False
        if self.settings.get("require_wake_word") and not wake_present:
            log(f"Нет кодового слова, пропускаю: {' '.join(tokens)}")
            return False
        return True

    def _simple_intent(self, intent):
        if intent == "list":
            installed = sum(1 for g in self.games.values() if g.get("installed", True))
            return self.respond(self.list_games_text(), speak_text=f"Установлено игр: {installed}.")
        if intent == "running":
            return self.respond(self.running_games_text())
        if intent == "history":
            return self.respond(history_summary())
        if intent == "categories":
            return self._categories_prompt()
        if intent == "help":
            return self.respond(self.help_text(), speak_text="")
        if intent == "rescan":
            return self.respond(self.rescan())
        if intent == "repeat":
            return self.respond(self.last_response or "Я пока ничего не говорил.")
        if intent == "close_all":
            return self.respond(self.close_all())
        if intent == "exit":
            self.stop_requested = True
            return self.respond("Выключаюсь.")
        return None

    def _ask_llm(self, text):
        if not self.llm_enabled or self.llm is None:
            return None
        if len(normalize_text(text)) < 3:
            return None
        if time.time() < self._llm_failed_until:
            return None
        try:
            if not self.llm.available():
                self._llm_failed_until = time.time() + 15.0
                return None
            titles = [g.get("title", k) for k, g in self.games.items()]
            installed_titles = [g.get("title", k) for k, g in self.games.items()
                                if g.get("installed", True)]
            running = [g.get("title", k) for k, g in self.running_games()]
            result = self.llm.interpret(text, titles, running_titles=running,
                                        hints=dict(self._llm_hints_cache),
                                        installed_titles=installed_titles,
                                        categories=self.available_categories())
        except Exception as exc:  # noqa: BLE001
            log(f"LLM недоступна: {exc}")
            self._llm_failed_until = time.time() + 30.0
            return None
        if result is None:
            self._llm_failed_until = time.time() + 3.0
            return None
        return result

    def _execute_llm_intent(self, result):
        intent = str(result.get("intent") or "").strip().lower()
        title = result.get("game")
        if not intent or intent == "none":
            return None
        if intent in ("list", "running", "history", "help", "rescan", "repeat", "exit", "close_all"):
            log(f"LLM: {intent}")
            return self._simple_intent(intent)
        if intent == "categories":
            log("LLM: categories")
            return self._categories_prompt()
        if intent == "recommend":
            raw_cat = result.get("category")
            cat = normalize_category_name(raw_cat) if raw_cat else ""
            matched = None
            if cat:
                for name in self._all_category_names():
                    if normalize_text(name) == normalize_text(cat):
                        matched = name
                        break
            log(f"LLM: recommend {matched or cat or '—'}")
            if matched:
                return self._recommend_for_category(matched)
            return self._categories_prompt()
        if intent not in ("launch", "close"):
            return None
        key = self._key_by_title(title)
        log(f"LLM: {intent} {title or '—'}")
        if intent == "launch":
            if not key:
                for cand in (self._last_query_raw, self._last_query):
                    if cand:
                        m, _, _ = match_game(cand, self.games)
                        if m is not None:
                            log(f"Fallback после LLM: «{cand}» -> {m['title']}")
                            return self.respond(self.do_launch(m["key"], m["game"]))
                return None
            return self.respond(self.do_launch(key, self.games[key]))
        if key:
            return self.respond(self.do_close(key, self.games[key]))
        running = self.running_games()
        if len(running) == 1:
            rkey, rgame = running[0]
            return self.respond(self.do_close(rkey, rgame))
        if not running:
            return self.respond("Ничего не запущено.")
        names = ", ".join(g.get("title", k) for k, g in running)
        return self.respond(f"Какую игру закрыть: {names}?")

    # -- GigaAM + несколько команд в одной фразе -------------------------------

    def process_utterance(self, vosk_text, audio=None):
        vosk_text = str(vosk_text or "").strip()
        tokens = normalize_text(vosk_text).split()
        if tokens and self._standby_gate(tokens):
            prev_awake_ctx = self._awake_ctx
            self._awake_ctx = True
            try:
                return self._process_awake_utterance(vosk_text, tokens, audio)
            finally:
                self._awake_ctx = prev_awake_ctx
        if not audio:
            return None
        if tokens and len(tokens) <= 4 and self.settings.get("standby_mode", True):
            log(f"Vosk (сон): {vosk_text}")
        refined = self._wake_gigaam_refine(tokens, audio)
        if not refined:
            return None
        refined_tokens = normalize_text(refined).split()
        if not refined_tokens:
            return None
        if not self._standby_gate(refined_tokens):
            if len(refined_tokens) <= 4:
                log(f"GigaAM (сон): {refined}")
            self._wake_refine_skip_until = time.time() + 5.0
            return None
        prev_awake_ctx = self._awake_ctx
        self._awake_ctx = True
        try:
            return self._process_awake_utterance(refined, refined_tokens, None, source="GigaAM")
        finally:
            self._awake_ctx = prev_awake_ctx

    @staticmethod
    def _audio_rms(audio):
        try:
            import numpy as np
            data = np.frombuffer(audio, dtype=np.int16).astype(np.float32)
            if data.size == 0:
                return 0.0
            return float(np.sqrt(np.mean(data * data)))
        except Exception:  # noqa: BLE001
            return 0.0

    def _looks_like_wake(self, tokens):
        """Грубая проверка: может ли фраза быть плохо расслышанным кодовым словом."""
        wake_words = self._wake_words_norm()
        if not wake_words:
            return False
        candidates = [str(t) for t in tokens]
        for first, second in zip(tokens, tokens[1:]):
            candidates.append(first + second)
        for cand in candidates:
            if len(cand) < 3:
                continue
            for wake in wake_words:
                if not wake:
                    continue
                if cand == wake:
                    return True
                wlen = len(wake)
                if abs(len(cand) - wlen) > max(3, wlen // 2 + 1):
                    continue
                if SequenceMatcher(None, cand, wake).ratio() >= 0.45:
                    return True
        return False

    def _wake_gigaam_refine(self, tokens, audio):
        """В режиме сна перепроверяет короткую фразу через GigaAM (ловит плохо расслышанное кодовое слово)."""
        if self.dry_run or self.gigaam is None or not audio:
            return None
        if not self.settings.get("use_gigaam", True):
            return None
        if time.time() < self._wake_refine_skip_until:
            return None
        if tokens:
            if len(tokens) > 4:
                return None
            if not self._looks_like_wake(tokens):
                return None
        duration = len(audio) / 32000.0
        max_duration = 5.0 if tokens else 3.0
        if duration < 0.2 or duration > max_duration:
            return None
        if self._audio_rms(audio) < 50.0:
            return None
        try:
            refined = self.gigaam.transcribe(audio, timeout=10.0)
        except TypeError:
            refined = self.gigaam.transcribe(audio)
        except Exception as exc:  # noqa: BLE001
            log(f"GigaAM (сон): ошибка — {exc}")
            self._wake_refine_skip_until = time.time() + 5.0
            return None
        if not refined:
            self._wake_refine_skip_until = time.time() + 5.0
            return None
        refined = str(refined).strip()
        return refined or None

    def _process_awake_utterance(self, vosk_text, tokens, audio=None, source="Vosk"):
        log(f"{source}: {vosk_text}")
        if self._is_emergency_tokens(tokens):
            response = self.process(vosk_text)
            if response:
                self._finish_response_sleep()
            return response
        if self.settings.get("standby_mode", True):
            rest, wake_only = self._strip_wake_tokens(tokens)
            if wake_only and not rest:
                ack = str(self.settings.get("wake_ack", "Слушаю") or "").strip()
                log("Кодовое слово — слушаю команду")
                if ack:
                    return self.respond(ack)
                return None
        refined = None
        if self.gigaam is not None and audio:
            refined = self.gigaam.transcribe(audio)
            if refined:
                log(f"GigaAM: {refined}")
            else:
                log("GigaAM не дала текст — использую вариант Vosk")
        if refined and self._is_emergency_tokens(normalize_text(refined).split()):
            response = self.process(refined)
            if response:
                self._finish_response_sleep()
            return response
        if self._pending_reminder:
            pending_response = self._maybe_pending_reminder_reply(refined or vosk_text)
            if pending_response is not None:
                self._finish_response_sleep()
                return pending_response
        if refined:
            if (audio and normalize_text(refined) != normalize_text(vosk_text)
                    and self._only_verb_without_game(refined)):
                if self._probe_vosk_fallback(vosk_text) is not None:
                    log(f"Vosk-fallback: беру вариант Vosk «{vosk_text}»")
                    alt = self.process_multi(vosk_text)
                    if alt:
                        self._finish_response_sleep()
                        return alt
            response = self.process_multi(refined)
            if response:
                self._finish_response_sleep()
                return response
            if normalize_text(refined) == normalize_text(vosk_text):
                return None
        response = self.process(vosk_text)
        if response:
            self._finish_response_sleep()
        return response

    def _maybe_pending_reminder_reply(self, text):
        pending = self._pending_reminder
        if not pending:
            return None
        if time.time() > float(pending.get("until") or 0):
            self._pending_reminder = None
            return None
        tokens = normalize_text(text).split()
        tokens, _wake = self._strip_wake_tokens(tokens)
        if not tokens:
            return None
        delay_sec = float(pending.get("delay_sec") or 0.0)
        delay_text = format_delay_ru(delay_sec)
        if (any(tok.startswith(("напомн", "напоми", "помни", "таймер")) for tok in tokens)
                and (extract_timer_delay(tokens) or extract_timer_delay(tokens, "на"))):
            self._pending_reminder = None
            return None
        cancel_words = ("отмена", "отмени", "отменить", "отмените", "забудь", "забудьте", "ничего")
        if tokens[0] in cancel_words or tokens[:2] == ["не", "надо"]:
            self._pending_reminder = None
            log("Команда: напоминание отменено")
            return self.respond("Хорошо, отменяю напоминание.")
        words = list(tokens)
        while words and (
            words[0] in ("мне", "пожалуйста", "что", "чтобы", "чтоб", "это", "ну", "а", "и", "о", "про")
            or words[0].startswith(("напомн", "напоми"))
        ):
            words.pop(0)
        reminder_text = " ".join(words).strip()
        if not reminder_text:
            sec = float(self.settings.get("standby_awake_sec", 30) or 30)
            pending["until"] = time.time() + max(1.0, sec)
            self._followup_nosleep = True
            return self.respond(f"О чём напомнить через {delay_text}?")
        self._pending_reminder = None
        if self.dry_run:
            return self.respond(
                f"[dry-run] Через {delay_text} напомню: {reminder_text}.", speak_text="",
            )
        self._schedule_reminder(reminder_text, delay_sec)
        log(f"Команда: напоминание «{reminder_text}» через {delay_text}")
        return self.respond(f"Хорошо. Напомню через {delay_text}: {reminder_text}.")

    def _probe_vosk_fallback(self, text):
        """Проверяет, даёт ли Vosk-вариант уверенную команду launch/close (без выполнения)."""
        tokens = normalize_text(text).split()
        if not tokens:
            return None
        tokens, wake_present = self._strip_wake_tokens(tokens)
        if not tokens:
            return None
        if (self.settings.get("require_wake_word") and not wake_present
                and not self._in_awake_window()):
            return None
        for idx, tok in enumerate(tokens):
            lab = self._classify_verb(tok)
            if not lab:
                continue
            rest = tokens[:idx] + tokens[idx + 1:]
            query_raw = " ".join(rest).strip()
            query = " ".join(t for t in rest if t not in FILLERS).strip()
            if not query:
                continue
            m, _, _ = match_game(query, self.games)
            if m is None and query_raw and query_raw != query:
                m, _, _ = match_game(query_raw, self.games)
            if m is not None:
                return lab, m
            return None
        return None

    def _split_utterance(self, tokens):
        # Фраза про категории/подбор — единая команда, её нельзя резать по «поиграть».
        if self._is_categories_request(tokens):
            return [list(tokens)]
        cat = self._category_from_tokens(tokens)
        if cat and self._category_preference_like(tokens):
            return [list(tokens)]
        exact_verbs = set(LAUNCH_VERBS) | set(CLOSE_VERBS)
        boundaries = set()
        for i in range(1, len(tokens)):
            if tokens[i] in exact_verbs:
                boundaries.add(i)
        phrases = []
        for intent, plist in SPECIAL_PHRASES.items():
            if intent == "categories":
                continue
            phrases.extend(plist)
        phrases += list(EXIT_PHRASES) + list(EMERGENCY_PHRASES)
        for phrase in phrases:
            p = normalize_text(phrase).split()
            if not p:
                continue
            for i in range(1, len(tokens) - len(p) + 1):
                if tokens[i:i + len(p)] == p:
                    boundaries.add(i)
        wake_len = self._wake_prefix_len(tokens)
        cleaned = set()
        for b in boundaries:
            if wake_len and b <= wake_len:
                continue
            cleaned.add(b)
        cuts = [0] + sorted(cleaned) + [len(tokens)]
        return [tokens[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1) if tokens[cuts[i]:cuts[i + 1]]]

    def process_multi(self, text):
        tokens = normalize_text(text).split()
        if not tokens:
            return None
        if self._is_emergency_tokens(tokens):
            return self.process(text)
        timer_response = self._maybe_timer_request(tokens)
        if timer_response is not None:
            return timer_response
        chunks = self._split_utterance(tokens)
        wake_len = self._wake_prefix_len(tokens)
        wake_prefix = tokens[:wake_len] if wake_len else []
        last = None
        for idx, chunk in enumerate(chunks):
            if idx > 0 and wake_prefix and self._wake_prefix_len(chunk) == 0:
                chunk = list(wake_prefix) + chunk
            response = self.process(" ".join(chunk))
            if response:
                last = response
        return last

    # -- main entry ----------------------------------------------------------

    def _only_verb_without_game(self, text):
        tokens, _ = self._strip_wake_tokens(normalize_text(text).split())
        for i, tok in enumerate(tokens):
            if self._classify_verb(tok):
                rest = [t for t in tokens[:i] + tokens[i + 1:] if t not in FILLERS]
                return not rest
        return False

    @staticmethod
    def _is_emergency_tokens(tokens):
        return any(phrase_in(tokens, p) for p in EMERGENCY_PHRASES)

    def _restore_session_files(self):
        for path, data in (self._session_file_snapshots or {}).items():
            try:
                if data is None:
                    if path.exists():
                        path.unlink()
                else:
                    path.write_bytes(data)
            except OSError:
                pass

    def _close_session_launchers(self):
        if psutil is None:
            return
        current = _processes_by_names(self._launcher_names)
        for pid, proc in current.items():
            if pid in self._initial_launcher_pids:
                continue
            try:
                kill_process_tree(proc)
            except Exception:
                pass
        try:
            for proc in psutil.process_iter(["pid", "name", "cmdline"]):
                try:
                    cmd = " ".join(proc.info.get("cmdline") or []).lower()
                except Exception:
                    cmd = ""
                if "launcher_click_helper.py" in cmd:
                    kill_process_tree(proc)
        except Exception:
            pass
        if getattr(self, "_ollama_started", False):
            try:
                for proc in psutil.process_iter(["pid", "name"]):
                    name = str((proc.info or {}).get("name") or "").lower()
                    if name in ("ollama.exe", "ollama"):
                        kill_process_tree(proc)
            except Exception:
                pass

    def _schedule_gui_watchdog(self):
        """Если GUI не закрылся сам после маркера — завершить его через 6 секунд."""
        if psutil is None or not IS_WINDOWS:
            return
        gui = None
        try:
            parent = psutil.Process(os.getpid()).parent()
            for _ in range(4):
                if parent is None:
                    break
                try:
                    cmd = " ".join(parent.cmdline() or []).lower()
                except Exception:
                    cmd = ""
                if "voice_games_gui.py" in cmd:
                    gui = parent
                    break
                parent = parent.parent()
        except Exception:
            gui = None
        if gui is None:
            return

        def watchdog():
            time.sleep(6)
            try:
                if gui.is_running() and gui.status() != psutil.STATUS_ZOMBIE:
                    try:
                        gui.terminate()
                        gui.wait(timeout=2)
                    except Exception:
                        try:
                            gui.kill()
                        except Exception:
                            pass
            except Exception:
                pass

        threading.Thread(target=watchdog, name="emergency-gui-watchdog", daemon=True).start()

    def _ensure_timer_thread(self):
        with self._timer_lock:
            if self._timer_thread is not None and self._timer_thread.is_alive():
                return
            self._timer_stop = threading.Event()
            self._timer_thread = threading.Thread(
                target=self._timer_loop, args=(self._timer_stop,), name="game-timer", daemon=True,
            )
            self._timer_thread.start()

    def _stop_timers(self, clear_file=False):
        with self._timer_lock:
            self._timers.clear()
            stop = self._timer_stop
            self._timer_stop = None
            self._timer_thread = None
        if stop is not None:
            stop.set()
        if clear_file and not self.dry_run:
            try:
                if TIMERS_FILE.exists():
                    TIMERS_FILE.unlink()
            except OSError:
                pass

    def _active_timers_payload(self):
        with self._timer_lock:
            return [
                {
                    "action": e.get("action"),
                    "key": e.get("key") or "",
                    "title": e.get("title") or "",
                    "text": e.get("text") or "",
                    "delay_sec": float(e.get("delay_sec") or 0.0),
                    "due": float(e.get("due") or 0.0),
                    "warn_at": e.get("warn_at"),
                    "warned": bool(e.get("warned")),
                }
                for e in self._timers if not e.get("fired")
            ]

    def _save_timers(self):
        if self.dry_run:
            return
        try:
            payload = self._active_timers_payload()
            tmp = TIMERS_FILE.with_name(TIMERS_FILE.name + ".tmp")
            tmp.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
            os.replace(tmp, TIMERS_FILE)
        except Exception as exc:  # noqa: BLE001
            log(f"Не удалось сохранить таймеры: {exc}")

    def restore_timers(self):
        if self.dry_run or getattr(self, "_timers_restored", False):
            return 0
        self._timers_restored = True
        if not TIMERS_FILE.is_file():
            return 0
        try:
            raw = json.loads(TIMERS_FILE.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            log(f"Не удалось прочитать таймеры: {exc}")
            return 0
        if not isinstance(raw, list):
            return 0
        now = time.time()
        warn_sec = float(self.TIMER_WARN_SEC or 0.0)
        restored = []
        for item in raw:
            if not isinstance(item, dict):
                continue
            action = str(item.get("action") or "")
            if action not in ("launch", "close", "close_all", "reminder"):
                continue
            try:
                due = float(item.get("due"))
            except (TypeError, ValueError):
                continue
            if due <= 0:
                continue
            title = str(item.get("title") or "")
            text = str(item.get("text") or title)
            key = str(item.get("key") or "")
            warned = bool(item.get("warned"))
            warn_at = None
            if action == "reminder":
                warned = True
            else:
                if item.get("warn_at") is not None:
                    try:
                        warn_at = float(item.get("warn_at"))
                    except (TypeError, ValueError):
                        warn_at = None
                if warn_at is None and not warned and warn_sec > 0 and due - now > warn_sec:
                    warn_at = due - warn_sec
            try:
                delay_sec = float(item.get("delay_sec") or 0.0)
            except (TypeError, ValueError):
                delay_sec = 0.0
            restored.append({
                "action": action, "key": key, "title": title, "text": text,
                "delay_sec": delay_sec, "due": due, "warn_at": warn_at,
                "warned": warned, "fired": False,
            })
        if not restored:
            return 0
        with self._timer_lock:
            self._timers.extend(restored)
        self._ensure_timer_thread()
        log(f"Таймеры восстановлены: {len(restored)}")
        return len(restored)

    def _schedule_game_timer(self, action, key, title, delay_sec):
        now = time.time()
        delay_sec = max(0.05, float(delay_sec))
        warn_sec = float(self.TIMER_WARN_SEC or 0.0)
        warn_at = None
        if warn_sec > 0 and delay_sec > warn_sec:
            warn_at = now + delay_sec - warn_sec
        entry = {
            "action": action,
            "key": key,
            "title": title,
            "text": "",
            "delay_sec": delay_sec,
            "due": now + delay_sec,
            "warn_at": warn_at,
            "warned": False,
            "fired": False,
        }
        with self._timer_lock:
            self._timers.append(entry)
        self._save_timers()
        self._ensure_timer_thread()
        due_str = datetime.fromtimestamp(entry["due"]).strftime("%H:%M:%S")
        log(f"Таймер: {action} {title or 'все игры'} через {format_delay_ru(delay_sec)} (в {due_str})")
        return entry

    def _schedule_reminder(self, text, delay_sec):
        now = time.time()
        delay_sec = max(0.05, float(delay_sec))
        text = str(text or "").strip()
        entry = {
            "action": "reminder",
            "key": "",
            "title": text,
            "text": text,
            "delay_sec": delay_sec,
            "due": now + delay_sec,
            "warn_at": None,
            "warned": True,
            "fired": False,
        }
        with self._timer_lock:
            self._timers.append(entry)
        self._save_timers()
        self._ensure_timer_thread()
        due_str = datetime.fromtimestamp(entry["due"]).strftime("%H:%M:%S")
        log(f"Таймер: напоминание «{text}» через {format_delay_ru(delay_sec)} (в {due_str})")
        return entry

    def _timer_loop(self, stop_event):
        while not stop_event.is_set():
            if self.stop_requested or self.emergency_requested:
                return
            now = time.time()
            events = []
            next_at = None
            changed = False
            with self._timer_lock:
                for entry in list(self._timers):
                    if entry["fired"]:
                        try:
                            self._timers.remove(entry)
                        except ValueError:
                            pass
                        changed = True
                        continue
                    due = entry["due"]
                    warn_at = entry.get("warn_at")
                    if now >= due:
                        entry["fired"] = True
                        entry["warned"] = True
                        events.append(("fire", dict(entry)))
                        try:
                            self._timers.remove(entry)
                        except ValueError:
                            pass
                        changed = True
                        continue
                    if warn_at is not None and not entry["warned"]:
                        if now >= warn_at:
                            entry["warned"] = True
                            events.append(("warn", dict(entry)))
                            changed = True
                        else:
                            next_at = warn_at if next_at is None else min(next_at, warn_at)
                    next_at = due if next_at is None else min(next_at, due)
            if changed:
                self._save_timers()
            for kind, entry in events:
                try:
                    self._run_timer_event(kind, entry)
                except Exception as exc:  # noqa: BLE001
                    log(f"Ошибка таймера ({kind}): {exc}")
            timeout = 0.5
            if next_at is not None:
                timeout = max(0.05, min(0.5, next_at - time.time()))
            stop_event.wait(timeout)

    def _run_timer_event(self, kind, entry):
        action = entry.get("action")
        title = entry.get("title") or entry.get("key") or ""
        if kind == "warn":
            if action == "reminder":
                return
            if action == "launch":
                text = "До включения игры осталась минута."
            elif action == "close_all":
                text = "До выключения игр осталась минута."
            else:
                text = "До выключения игры осталась минута."
            log(f"Таймер: напоминание — {text}")
            self.respond(text)
            return
        if action == "reminder":
            text = entry.get("text") or entry.get("title") or ""
            phrase = format_reminder_phrase(text)
            log(f"Таймер: напоминание — {phrase}")
            show_reminder_popup(phrase)
            self.respond(phrase)
            return
        if action == "close_all":
            result = self.close_all()
        elif action == "launch":
            key = entry.get("key")
            game = self.games.get(key) or {"title": title}
            result = self.do_launch(key, game)
        elif action == "close":
            key = entry.get("key")
            game = self.games.get(key)
            result = self.do_close(key, game) if game is not None else f"{title} не запущена."
        else:
            return
        log(f"Таймер сработал: {action} {title}")
        self.respond(result)

    def _activity_tokens_split(self, tokens):
        """Отделяет вводные слова и слово выхода. Возвращает (exit?, остаток)."""
        toks = [str(t) for t in (tokens or []) if str(t).strip()]
        i = 0
        while i < len(toks) and (toks[i] in ACTIVITY_LEAD_WORDS or toks[i] in FILLERS):
            i += 1
        rest = toks[i:]
        if not rest:
            return False, []
        is_exit = rest[0] in ACTIVITY_EXIT_WORDS
        if is_exit:
            rest = rest[1:]
            while rest and (rest[0] in ACTIVITY_LEAD_WORDS or rest[0] in FILLERS):
                rest = rest[1:]
        return is_exit, rest

    def _is_activity_tokens(self, tokens):
        acts = self._activity_map()
        if not acts:
            return False
        is_exit, rest = self._activity_tokens_split(tokens)
        if not rest:
            return False
        act_id, _act = match_activity(rest, acts)
        if not act_id:
            return False
        return True if is_exit else True

    def _maybe_activity_request(self, tokens):
        acts = self._activity_map()
        if not acts:
            return None
        is_exit, rest = self._activity_tokens_split(tokens)
        if is_exit and not rest:
            names = ", ".join(str((a or {}).get("title") or k) for k, a in acts.items())
            return f"Какую деятельность завершить? Доступны: {names}."
        if is_exit:
            act_id, _act = match_activity(rest, acts)
            if act_id:
                return self._exit_activity(act_id)
            return None
        if not rest:
            return None
        act_id, _act = match_activity(rest, acts)
        if not act_id:
            return None
        return self._run_activity(act_id)

    def _run_activity(self, act_id):
        act = self._activity_map().get(act_id)
        if not isinstance(act, dict):
            return "Такая деятельность не настроена."
        title = str(act.get("title") or act_id)
        catalog = self._activity_catalog()
        dry = self.dry_run
        close_msgs = []
        if act.get("close_games"):
            skip_music = bool(act.get("play_music"))
            for key, g in self.running_games():
                launch = (g or {}).get("launch") or {}
                is_music = (str((g or {}).get("source") or "") == "music"
                            or str(launch.get("after_launch") or "").lower() == "music_play")
                if skip_music and is_music:
                    continue
                close_msgs.append(self.do_close(key, g))
        opened = []
        unavailable = []
        failed = []
        started = []
        app_ids = [str(a) for a in (act.get("apps") or []) if str(a).strip()]
        for app_id in app_ids:
            app = catalog.get(app_id)
            if not isinstance(app, dict):
                unavailable.append(f"{app_id} (неизвестная программа)")
                continue
            app_title = str(app.get("title") or app_id)
            if not app.get("installed"):
                unavailable.append(app_title)
                continue
            if dry:
                opened.append(app_title)
                started.append(app_id)
                continue
            ok, msg = start_work_app(app_id, app)
            if ok:
                opened.append(app_title)
                started.append(app_id)
            else:
                log(msg)
                failed.append(f"{app_title}: {msg}")
        music_msg = ""
        if act.get("play_music"):
            music_msg = self._launch_music_default()
        self._activity_sessions[str(act_id)] = started
        if dry:
            text = f"[dry-run] Начинаю «{title}»"
            if opened:
                text += f" — {', '.join(opened)}"
            if close_msgs:
                text += f" · закрываю игры ({len(close_msgs)})"
            if unavailable:
                text += f" · не установлено: {', '.join(unavailable)}"
            if failed:
                text += f" · ошибка: {'; '.join(failed)}"
            if music_msg:
                clean = music_msg.strip()
                if clean.startswith("[dry-run] "):
                    clean = clean[len("[dry-run] "):]
                text += " · " + clean.rstrip(".")
            text += "."
            log(f"Команда: активность {act_id} ({title})")
            return text
        if not app_ids and not close_msgs and not music_msg:
            return f"Деятельность «{title}» не настроена — не выбрано ни одной программы."
        msgs = []
        if close_msgs:
            msgs.append("Закрываю запущенные игры.")
        if opened:
            msgs.append("Открываю: " + ", ".join(opened) + ".")
        if unavailable:
            msgs.append("Пропущено (не установлено): " + ", ".join(unavailable) + ".")
        if failed:
            msgs.append("Не получилось: " + "; ".join(failed) + ".")
        if music_msg:
            msgs.append(str(music_msg))
        text = f"Начинаю «{title}». " + " ".join(msgs)
        log(f"Команда: активность {act_id} ({title})")
        return text

    def _exit_activity(self, act_id):
        act = self._activity_map().get(act_id)
        title = str((act or {}).get("title") or act_id)
        started = self._activity_sessions.pop(str(act_id), None)
        catalog = self._activity_catalog()
        if started is None:
            started = []
        if self.dry_run:
            names = []
            for app_id in started:
                app = catalog.get(str(app_id))
                names.append(str((app or {}).get("title") or app_id))
            log(f"Команда: завершение активности {act_id} ({title})")
            return (f"[dry-run] Завершаю «{title}»: закрываю "
                    f"{', '.join(names) or 'ничего не открыто'}.")
        messages = []
        for app_id in started:
            app = catalog.get(str(app_id))
            if not isinstance(app, dict):
                continue
            _ok, msg = close_work_app(str(app_id), app)
            messages.append(msg)
        log(f"Команда: завершение активности {act_id} ({title})")
        if not messages:
            return f"Деятельность «{title}» сейчас не активна."
        return f"Деятельность «{title}» завершена. " + " ".join(messages)

    def _maybe_timer_request(self, tokens):
        clean_tokens, _wake = self._strip_wake_tokens(list(tokens))
        has_timer_word = any(tok.startswith("таймер") for tok in clean_tokens)
        has_remind_word = any(
            tok.startswith(("напомн", "напоми", "помни")) for tok in clean_tokens
        )
        parsed = extract_timer_delay(clean_tokens)
        if not parsed and (has_timer_word or has_remind_word):
            parsed = extract_timer_delay(clean_tokens, "на")
        if not parsed:
            return None
        delay_sec, remaining, _delay_phrase = parsed
        delay_text = format_delay_ru(delay_sec)
        remind_idx = None
        remind_span = 1
        for idx, tok in enumerate(remaining):
            if tok.startswith(("напомн", "напоми")):
                remind_idx = idx
                break
            if tok.startswith("помни"):
                remind_idx = idx
                if idx > 0 and remaining[idx - 1] == "на":
                    remind_idx = idx - 1
                    remind_span = 2
                break
        timer_idx = None
        if remind_idx is None:
            for idx, tok in enumerate(remaining):
                if tok.startswith("таймер"):
                    timer_idx = idx
                    break
        if remind_idx is not None or timer_idx is not None:
            if remind_idx is not None:
                words = [
                    t for i, t in enumerate(remaining)
                    if not (remind_idx <= i < remind_idx + remind_span)
                ]
            else:
                words = [t for i, t in enumerate(remaining) if i != timer_idx]
            while words and words[0] in (
                "мне", "пожалуйста", "что", "чтобы", "чтоб", "о", "об", "про", "насчет", "том",
                "ка", "поставь", "поставьте", "ставь", "заведи", "создай", "установи",
                "включи", "запусти", "на", "и", "а",
            ):
                words.pop(0)
            text = " ".join(words).strip()
            if not text:
                sec = float(self.settings.get("standby_awake_sec", 30) or 30)
                self._pending_reminder = {
                    "delay_sec": float(delay_sec),
                    "until": time.time() + max(1.0, sec),
                }
                self._followup_nosleep = True
                return self.respond(f"О чём напомнить через {delay_text}?")
            if self.dry_run:
                return self.respond(
                    f"[dry-run] Через {delay_text} напомню: {text}.", speak_text="",
                )
            self._schedule_reminder(text, delay_sec)
            log(f"Команда: напоминание «{text}» через {delay_text}")
            return self.respond(f"Хорошо. Напомню через {delay_text}: {text}.")
        verb_label = None
        verb_index = None
        for idx, tok in enumerate(remaining):
            lab = self._classify_verb(tok)
            if lab:
                verb_label, verb_index = lab, idx
                break
        if verb_label not in ("launch", "close"):
            return None
        rest_raw = remaining[:verb_index] + remaining[verb_index + 1:]
        query_raw = " ".join(rest_raw).strip()
        query = " ".join(t for t in rest_raw if t not in FILLERS).strip()

        if verb_label == "launch":
            if not query:
                return self.respond(f"Какую игру запустить через {delay_text}?")
            match, score, _others = match_game(query, self.games)
            if match is None and query_raw and query_raw != query:
                match, score, _others = match_game(query_raw, self.games)
            if match is None:
                return self.respond(f"Не нашла игру «{query_raw or query}».")
            key = match["key"]
            game = match["game"]
            title = game.get("title", key)
            if game.get("installed") is False:
                return self.respond(f"Игра {title} не установлена.")
            if self.dry_run:
                return self.respond(f"[dry-run] Через {delay_text} запущу игру {title}.", speak_text="")
            self._schedule_game_timer("launch", key, title, delay_sec)
            log(f"Команда: {query_raw} -> launch {title} через {delay_text}")
            return self.respond(f"Хорошо. Запущу {title} через {delay_text}.")

        if query in ("все", "всё"):
            if self.dry_run:
                return self.respond(f"[dry-run] Через {delay_text} закрою все игры.", speak_text="")
            self._schedule_game_timer("close_all", "", "все игры", delay_sec)
            return self.respond(f"Хорошо. Закрою все игры через {delay_text}.")
        if not query:
            running = self.running_games()
            if not running:
                return self.respond(
                    f"Сейчас ничего не запущено. Скажи, какую игру выключить через {delay_text}."
                )
            if len(running) > 1:
                names = ", ".join(g.get("title", k) for k, g in running)
                return self.respond(
                    f"Запущено несколько игр: {names}. Скажи, какую выключить через {delay_text}."
                )
            key, game = running[0]
            title = game.get("title", key)
        else:
            match, score, _others = match_game(query, self.games)
            if match is None and query_raw and query_raw != query:
                match, score, _others = match_game(query_raw, self.games)
            if match is None:
                return self.respond(f"Не нашла игру «{query_raw or query}».")
            key = match["key"]
            game = match["game"]
            title = game.get("title", key)
        if self.dry_run:
            return self.respond(f"[dry-run] Через {delay_text} закрою игру {title}.", speak_text="")
        self._schedule_game_timer("close", key, title, delay_sec)
        log(f"Команда: {query_raw or title} -> close {title} через {delay_text}")
        return self.respond(f"Хорошо. Закрою {title} через {delay_text}.")

    def _emergency_cleanup(self):
        self.emergency_requested = True
        self.stop_requested = True
        self._awake_until = 0.0
        self._stop_timers(clear_file=True)
        log("Экстренная команда «суицид»: закрываю игры и музыку, очищаю следы сеанса")
        for key, game in list(self.games.items()):
            if not isinstance(game, dict) or game.get("installed") is False:
                continue
            try:
                procs = find_game_processes(game, include_launchers=True)
            except Exception:
                procs = []
            if not procs:
                continue
            saved = game.get("_close_timeout")
            game["_close_timeout"] = 1.0
            try:
                close_game(key, game)
            except Exception as exc:
                log(f"Не удалось закрыть {game.get('title', key)}: {exc}")
            finally:
                if saved is None:
                    game.pop("_close_timeout", None)
                else:
                    game["_close_timeout"] = saved
        try:
            self._close_session_launchers()
        except Exception as exc:
            log(f"Экстренная очистка лаунчеров: {exc}")
        for obj in (self.speaker, self.gigaam):
            if obj is not None and hasattr(obj, "close"):
                try:
                    obj.close()
                except Exception:
                    pass
        self._restore_session_files()
        try:
            print(EMERGENCY_MARKER, flush=True)
        except Exception:
            pass
        self._schedule_gui_watchdog()

    def _emergency_exit(self):
        if self.dry_run:
            return self.respond(
                "[dry-run] Экстренное завершение: закрою игры и музыку, очищу следы и выйду.",
                speak_text="",
            )
        self.last_response = "Выключаюсь."
        log("Ответ: Выключаюсь.")
        try:
            self._emergency_cleanup()
        except Exception as exc:
            log(f"Ошибка экстренного завершения: {exc}")
            self.stop_requested = True
        return "Выключаюсь."

    def process(self, raw_text):
        raw = str(raw_text or "").strip()
        if not raw:
            return None
        tokens = normalize_text(raw).split()
        if not tokens:
            return None
        self._last_query_raw = ""
        self._last_query = ""
        self._last_action = None

        tokens, wake_present = self._strip_wake_tokens(tokens)
        if not tokens:
            return None
        if self._is_emergency_tokens(tokens):
            return self._emergency_exit()
        if (self.settings.get("require_wake_word") and not wake_present
                and not self._in_awake_window()):
            log(f"Нет кодового слова, пропускаю: {raw}")
            return None

        text = " ".join(tokens)

        timer_response = self._maybe_timer_request(tokens)
        if timer_response is not None:
            return timer_response

        activity_response = self._maybe_activity_request(tokens)
        if activity_response is not None:
            return self.respond(
                activity_response, speak_text="" if self.dry_run else None,
            )

        music_action = self._music_control_intent(tokens)
        if music_action is None and len(tokens) <= 3 and ("дальше" in tokens or "назад" in tokens):
            if self._running_music_apps():
                music_action = "next" if "дальше" in tokens else "prev"
        if music_action is not None:
            return self.respond(self._music_control(music_action))

        category_response = self._maybe_category_request(tokens)
        if category_response is not None:
            return category_response

        for intent, phrases in SPECIAL_PHRASES.items():
            if any(phrase_in(tokens, p) for p in phrases):
                return self._simple_intent(intent)

        if any(phrase_in(tokens, p) for p in EXIT_PHRASES):
            self.stop_requested = True
            return self.respond("Выключаюсь.")

        if text == "стоп" or tokens == ["стоп"]:
            if wake_present or self.settings.get("require_wake_word"):
                self.stop_requested = True
                return self.respond("Выключаюсь.")
            return self.respond("Стоп — какую игру закрыть?")

        verb_label = None
        verb_index = None
        for idx, tok in enumerate(tokens):
            lab = self._classify_verb(tok)
            if lab:
                verb_label, verb_index = lab, idx
                break

        query_raw = ""
        others = []
        if verb_label is not None:
            query_raw = " ".join(tokens[:verb_index] + tokens[verb_index + 1:]).strip()
            query_tokens = tokens[:verb_index] + tokens[verb_index + 1:]
            query_tokens = [t for t in query_tokens if t not in FILLERS]
            query = " ".join(query_tokens).strip()

            if verb_label == "close" and query in ("все", "всё", "все игры", "игры", ""):
                if query == "":
                    return self.respond("Какую игру закрыть?")
                return self.respond(self.close_all())

            if verb_label == "launch" and not query:
                return self.respond("Какую игру запустить?")

            if verb_label == "launch" and self._is_any_game_query(query, query_raw):
                return self.respond(self._launch_any_game())

            if verb_label == "launch" and self._is_any_music_query(query, query_raw):
                return self.respond(self._launch_music_default())

            if verb_label == "close" and self._is_any_music_query(query, query_raw):
                return self.respond(self._close_music_default())

            self._last_query_raw = query_raw
            self._last_query = query
            match, score, others = match_game(query, self.games)
            if match is None and query_raw and query_raw != query:
                match, score, others = match_game(query_raw, self.games)
            if match is not None:
                key = match["key"]
                game = match["game"]
                log(f"Команда: {raw} -> {verb_label} {game.get('title')} (совпадение {score:.0f}, алиас «{match['alias']}»)")
                if verb_label == "launch":
                    return self.respond(self.do_launch(key, game))
                return self.respond(self.do_close(key, game))

        llm_result = self._ask_llm(text)
        if llm_result is not None:
            response = self._execute_llm_intent(llm_result)
            if response is not None:
                return response

        if verb_label is not None:
            return self.respond(f"Не нашла игру «{query_raw or query}».")

        log(f"Команда не распознана: {raw}")
        return None

    def _classify_verb(self, token):
        if token in LAUNCH_VERBS:
            return "launch"
        if token in CLOSE_VERBS:
            return "close"
        best = None
        for verb in LAUNCH_VERBS:
            if abs(len(verb) - len(token)) > 3:
                continue
            r = SequenceMatcher(None, token, verb).ratio()
            if r >= 0.82 and (best is None or r > best[0]):
                best = (r, "launch")
        for verb in CLOSE_VERBS:
            if abs(len(verb) - len(token)) > 3:
                continue
            r = SequenceMatcher(None, token, verb).ratio()
            if r >= 0.82 and (best is None or r > best[0]):
                best = (r, "close")
        return best[1] if best else None

    def rescan(self):
        before = set(self.games.keys())
        fresh, _report = discover_all_with_report()
        merge_games(self.data, fresh)
        save_json(GAMES_FILE, self.data)
        self._refresh_lookup()
        installed = sum(1 for g in self.games.values() if g.get("installed", True))
        added = len(set(self.games.keys()) - before)
        suffix = f" Новых игр: {added}." if added else ""
        return f"Список игр обновлён: установлено {installed}.{suffix}"


# ----------------------------------------------------------------------------
# Озвучивание ответов (SAPI, русский голос при наличии)
# ----------------------------------------------------------------------------


class Speaker:
    def __init__(self, enabled=True, rate=1, volume=1.0, output_device=None):
        self.enabled = enabled and IS_WINDOWS
        self.rate = rate
        self.volume = clamp_tts_volume(volume)
        self.output_device = output_device
        self.lock = threading.Lock()

    def say(self, text):
        if not self.enabled or not text:
            return
        clean = re.sub(r"[«»\"]", "", str(text)).replace("'", "''")
        sapi_volume = int(round(clamp_tts_volume(self.volume) * 100))
        if self.output_device is not None:
            self._say_to_output_device(clean, sapi_volume)
            return
        script = (
            "Add-Type -AssemblyName System.Speech; "
            "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
            "try { $s.SelectVoice('Microsoft Irina Desktop') } catch {}; "
            f"$s.Rate = {int(self.rate)}; $s.Volume = {max(0, min(100, sapi_volume))}; $s.Speak('{clean}')"
        )
        encoded = base64.b64encode(script.encode("utf-16le")).decode("ascii")
        with self.lock:
            try:
                proc = subprocess.Popen(
                    ["powershell", "-NoProfile", "-NonInteractive", "-WindowStyle", "Hidden",
                     "-EncodedCommand", encoded],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                    creationflags=CREATE_NO_WINDOW,
                )
                proc.wait(timeout=25)
            except Exception as exc:  # noqa: BLE001
                log(f"Озвучка недоступна: {exc}")

    def _say_to_output_device(self, clean, sapi_volume):
        """SAPI-голос в выбранные наушники/колонки: синтез в WAV + проигрывание через sounddevice."""
        tmp = Path(tempfile.gettempdir()) / f"vg_sapi_{os.getpid()}_{int(time.time() * 1000)}.wav"
        path_sql = str(tmp).replace("'", "''")
        script = (
            "Add-Type -AssemblyName System.Speech; "
            "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
            "try { $s.SelectVoice('Microsoft Irina Desktop') } catch {}; "
            f"$s.Rate = {int(self.rate)}; $s.Volume = {max(0, min(100, sapi_volume))}; "
            f"$s.SetOutputToWaveFile('{path_sql}'); $s.Speak('{clean}'); $s.Dispose()"
        )
        encoded = base64.b64encode(script.encode("utf-16le")).decode("ascii")
        with self.lock:
            try:
                proc = subprocess.Popen(
                    ["powershell", "-NoProfile", "-NonInteractive", "-WindowStyle", "Hidden",
                     "-EncodedCommand", encoded],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                    creationflags=CREATE_NO_WINDOW,
                )
                proc.wait(timeout=25)
                if tmp.is_file() and tmp.stat().st_size > 44:
                    _play_wav_on_device(tmp, self.output_device)
            except Exception as exc:  # noqa: BLE001
                log(f"Озвучка недоступна: {exc}")
            finally:
                try:
                    if tmp.exists():
                        tmp.unlink()
                except OSError:
                    pass


# ----------------------------------------------------------------------------
# Локальный нейроголос (Silero через tts_worker.py) с откатом на SAPI
# ----------------------------------------------------------------------------


class LocalTtsClient:
    """Клиент воркера tts_worker.py: синтез + проигрывание на выбранном устройстве вывода."""

    def __init__(self, voice="baya", rate=1.0, volume=1.0, idle_unload_sec=600, timeout=90.0, log_func=None,
                 worker_script="tts_worker.py", python_exe=None, engine_label="Silero TTS",
                 log_name="tts_worker.log", output_device=None):
        self.voice = (voice or "").strip()
        self.rate = float(rate or 1.0)
        self.volume = clamp_tts_volume(volume)
        self.output_device = output_device
        self.idle_unload_sec = int(idle_unload_sec or 600)
        self.timeout = float(timeout)
        self.log = log_func or log
        self.worker_path = BASE_DIR / worker_script
        self.python_exe = str(python_exe) if python_exe else sys.executable
        self.engine_label = engine_label
        self.log_name = log_name
        self.proc = None
        self._queue = queue.Queue()
        self._lock = threading.Lock()
        self._stderr_handle = None
        self.failed = False

    def describe(self):
        voice = self.voice or "по умолчанию"
        return f"{self.engine_label} ({voice}, CPU)"

    def _start(self):
        if not self.worker_path.is_file():
            raise FileNotFoundError(self.worker_path.name)
        env = os.environ.copy()
        if self.voice:
            env["TTS_VOICE"] = self.voice
        env["TTS_RATE"] = str(self.rate)
        env["TTS_VOLUME"] = str(clamp_tts_volume(self.volume))
        env["TTS_IDLE_UNLOAD_SEC"] = str(self.idle_unload_sec)
        try:
            self._stderr_handle = open(BASE_DIR / self.log_name, "a", encoding="utf-8", errors="replace")
            stderr_target = self._stderr_handle
        except OSError:
            stderr_target = subprocess.DEVNULL
        flags = CREATE_NO_WINDOW if IS_WINDOWS else 0
        self.proc = subprocess.Popen(
            [self.python_exe, "-u", str(self.worker_path)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr_target,
            text=True, encoding="utf-8", errors="replace", bufsize=1,
            cwd=str(BASE_DIR), creationflags=flags, env=env,
        )
        target = queue.Queue()
        self._queue = target
        threading.Thread(target=self._read_loop, args=(self.proc, target), daemon=True).start()

    @staticmethod
    def _read_loop(proc, target):
        try:
            for line in proc.stdout:
                target.put(line)
        except Exception:
            pass
        finally:
            target.put(None)

    def start(self):
        with self._lock:
            try:
                if self.proc is None or self.proc.poll() is not None:
                    self._start()
                return True
            except Exception as exc:  # noqa: BLE001
                self.log(f"TTS: не удалось запустить воркер: {exc}")
                self.failed = True
                return False

    def _request(self, payload, timeout):
        if self.proc is None or self.proc.poll() is not None:
            self._start()
        while True:
            try:
                self._queue.get_nowait()
            except queue.Empty:
                break
        self.proc.stdin.write(json.dumps(payload, ensure_ascii=False) + "\n")
        self.proc.stdin.flush()
        try:
            line = self._queue.get(timeout=timeout)
        except queue.Empty:
            raise TimeoutError("TTS-воркер не ответил вовремя")
        if line is None:
            raise RuntimeError("TTS-воркер завершился")
        return json.loads(line)

    def preload(self):
        if self.failed:
            return False
        with self._lock:
            try:
                resp = self._request({"cmd": "load"}, self.timeout)
            except Exception as exc:  # noqa: BLE001
                self.log(f"TTS: не удалось предзагрузить модель: {exc}")
                self.failed = True
                self._kill()
                return False
            if not resp.get("ok"):
                self.log(f"TTS: ошибка загрузки модели: {resp.get('error')}")
                self.failed = True
                return False
            return True

    def say(self, text):
        text = str(text or "").strip()
        if not text or self.failed:
            return False
        with self._lock:
            try:
                payload = {"cmd": "say", "text": text, "rate": self.rate,
                           "volume": clamp_tts_volume(self.volume)}
                if self.voice:
                    payload["voice"] = self.voice
                if self.output_device is not None:
                    payload["output_device"] = self.output_device
                resp = self._request(payload, self.timeout)
            except Exception as exc:  # noqa: BLE001
                self.log(f"TTS недоступен: {exc}")
                self.failed = True
                self._kill()
                return False
            if not resp.get("ok"):
                self.log(f"TTS: ошибка: {resp.get('error')}")
                self.failed = True
                return False
            return True

    def _kill(self):
        proc, self.proc = self.proc, None
        if proc is not None:
            try:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=3)
                    except Exception:
                        proc.kill()
            except Exception:
                pass
        if self._stderr_handle is not None:
            try:
                self._stderr_handle.close()
            except Exception:
                pass
            self._stderr_handle = None

    def close(self):
        with self._lock:
            proc = self.proc
            if proc is not None and proc.poll() is None:
                try:
                    proc.stdin.write(json.dumps({"cmd": "quit"}) + "\n")
                    proc.stdin.flush()
                    proc.wait(timeout=2)
                except Exception:
                    pass
            self._kill()


class FallbackSpeaker:
    """Сначала пробует локальный нейроголос, при сбое один раз переключается на SAPI."""

    def __init__(self, primary, fallback=None, log_func=None):
        self.primary = primary
        self.fallback = fallback
        self.log = log_func or log
        self._use_primary = True

    def describe(self):
        if self._use_primary and self.primary is not None and hasattr(self.primary, "describe"):
            return self.primary.describe()
        return "SAPI"

    def say(self, text):
        text = str(text or "").strip()
        if not text:
            return
        if self._use_primary and self.primary is not None:
            if self.primary.say(text):
                return
            self.log("TTS: локальный голос не сработал, перехожу на SAPI")
            self._use_primary = False
        if self.fallback is not None:
            self.fallback.say(text.replace("+", ""))

    def close(self):
        if self.primary is not None and hasattr(self.primary, "close"):
            try:
                self.primary.close()
            except Exception:
                pass


def _apply_volume_to_speaker(speaker, volume):
    """Меняет громкость уже созданного спикера (горячее применение настроек)."""
    if speaker is None:
        return
    vol = clamp_tts_volume(volume)
    targets = []
    if hasattr(speaker, "primary") or hasattr(speaker, "fallback"):
        targets.extend([getattr(speaker, "primary", None), getattr(speaker, "fallback", None)])
    else:
        targets.append(speaker)
    for target in targets:
        if target is not None and hasattr(target, "volume"):
            try:
                target.volume = vol
            except Exception:  # noqa: BLE001
                pass


def _apply_output_device_to_speaker(speaker, device):
    """Меняет устройство вывода уже созданного спикера (горячее применение настроек)."""
    if speaker is None:
        return
    targets = []
    if hasattr(speaker, "primary") or hasattr(speaker, "fallback"):
        targets.extend([getattr(speaker, "primary", None), getattr(speaker, "fallback", None)])
    else:
        targets.append(speaker)
    for target in targets:
        if target is not None and hasattr(target, "output_device"):
            try:
                target.output_device = device
            except Exception:  # noqa: BLE001
                pass


# ----------------------------------------------------------------------------
# GigaAM: локальное уточнение распознавания через воркер asr_worker.py
# ----------------------------------------------------------------------------


class GigaAmClient:
    """Клиент постоянно живущего воркера GigaAM (JSON-lines через stdin/stdout)."""

    def __init__(self, model="v3_rnnt", device="cpu", idle_unload_sec=300, timeout=40.0, log_func=None):
        self.model = model or "v3_rnnt"
        self.device = device or "cpu"
        self.idle_unload_sec = int(idle_unload_sec or 300)
        self.timeout = float(timeout)
        self.log = log_func or log
        self.worker_path = BASE_DIR / "asr_worker.py"
        self.proc = None
        self._queue = queue.Queue()
        self._lock = threading.Lock()
        self._stderr_handle = None
        self.failed_until = 0.0

    def describe(self):
        return f"GigaAM {self.model} ({self.device}), загружается при первой команде"

    def _start(self):
        if not self.worker_path.is_file():
            raise FileNotFoundError(f"Нет {self.worker_path.name}")
        env = os.environ.copy()
        env["GIGAAM_MODEL"] = self.model
        env["GIGAAM_DEVICE"] = self.device
        env["GIGAAM_IDLE_UNLOAD_SEC"] = str(self.idle_unload_sec)
        try:
            self._stderr_handle = open(BASE_DIR / "asr_worker.log", "a", encoding="utf-8", errors="replace")
            stderr_target = self._stderr_handle
        except OSError:
            stderr_target = subprocess.DEVNULL
        flags = CREATE_NO_WINDOW if IS_WINDOWS else 0
        self.proc = subprocess.Popen(
            [sys.executable, "-u", str(self.worker_path)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr_target,
            text=True, encoding="utf-8", errors="replace", bufsize=1,
            cwd=str(BASE_DIR), creationflags=flags, env=env,
        )
        self._queue = queue.Queue()
        threading.Thread(target=self._read_loop, args=(self.proc, self._queue), daemon=True).start()

    @staticmethod
    def _read_loop(proc, target):
        try:
            for line in proc.stdout:
                target.put(line)
        except Exception:
            pass
        finally:
            target.put(None)

    def start(self):
        with self._lock:
            try:
                if self.proc is None or self.proc.poll() is not None:
                    self._start()
                return True
            except Exception as exc:  # noqa: BLE001
                self.log(f"GigaAM: не удалось запустить воркер: {exc}")
                self.failed_until = time.time() + 60.0
                return False

    @staticmethod
    def _write_audio(audio_bytes):
        fd, path = tempfile.mkstemp(prefix="vg_cmd_", suffix=".wav")
        os.close(fd)
        with wave.open(path, "wb") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(16000)
            wf.writeframes(audio_bytes)
        return path

    def transcribe(self, audio_bytes, timeout=None):
        if not audio_bytes or len(audio_bytes) < 3200:
            return None
        timeout = float(timeout or self.timeout)
        with self._lock:
            if time.time() < self.failed_until:
                return None
            wav_path = None
            try:
                if self.proc is None or self.proc.poll() is not None:
                    self._start()
                while True:
                    try:
                        self._queue.get_nowait()
                    except queue.Empty:
                        break
                wav_path = self._write_audio(audio_bytes)
                self.proc.stdin.write(json.dumps({"wav": wav_path}, ensure_ascii=False) + "\n")
                self.proc.stdin.flush()
                try:
                    line = self._queue.get(timeout=timeout)
                except queue.Empty:
                    raise TimeoutError(f"GigaAM не ответила за {timeout:.0f} с")
                if line is None:
                    raise RuntimeError("ASR-воркер завершился")
                resp = json.loads(line)
            except Exception as exc:  # noqa: BLE001
                self.log(f"GigaAM недоступна: {exc}")
                self._kill()
                self.failed_until = time.time() + 30.0
                return None
            finally:
                if wav_path:
                    try:
                        os.remove(wav_path)
                    except OSError:
                        pass
            if not resp.get("ok"):
                self.log(f"GigaAM: ошибка воркера: {resp.get('error')}")
                return None
            return normalize_text(resp.get("text") or "")

    def _kill(self):
        proc, self.proc = self.proc, None
        if proc is not None:
            try:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=3)
                    except Exception:
                        proc.kill()
            except Exception:
                pass
        if self._stderr_handle is not None:
            try:
                self._stderr_handle.close()
            except Exception:
                pass
            self._stderr_handle = None

    def close(self):
        with self._lock:
            proc = self.proc
            if proc is not None and proc.poll() is None:
                try:
                    proc.stdin.write(json.dumps({"cmd": "quit"}) + "\n")
                    proc.stdin.flush()
                    proc.wait(timeout=2)
                except Exception:
                    pass
            self._kill()


# ----------------------------------------------------------------------------
# Распознавание речи (Vosk)
# ----------------------------------------------------------------------------


def load_vosk():
    try:
        from vosk import KaldiRecognizer, Model, SetLogLevel
    except ImportError:
        raise SystemExit("Не установлена библиотека vosk. Установите зависимости: pip install -r requirements.txt")
    if not MODEL_DIR.is_dir():
        raise SystemExit(f"Не найдена модель распознавания речи: {MODEL_DIR}")
    SetLogLevel(-1)
    return Model, KaldiRecognizer


def build_grammar(games, settings, activities=None):
    words = set()
    for key, game in games.items():
        for alias in all_aliases(key, game):
            for tok in alias.split():
                if CYR_RE.search(tok) and not LAT_RE.search(tok) and not any(ch.isdigit() for ch in tok):
                    words.add(tok)
    for verb in LAUNCH_VERBS + CLOSE_VERBS:
        words.add(verb)
    for filler in FILLERS:
        if not LAT_RE.search(filler):
            words.add(filler)
    for w in list(settings.get("wake_words") or []) + sorted(WAKE_EXTRA):
        for tok in normalize_text(w).split():
            words.add(tok)
    for phrases in SPECIAL_PHRASES.values():
        for phrase in phrases:
            for tok in normalize_text(phrase).split():
                words.add(tok)
    for phrase in list(EXIT_PHRASES) + list(EMERGENCY_PHRASES):
        for tok in normalize_text(phrase).split():
            words.add(tok)
    for tok in TIMER_GRAMMAR_WORDS:
        words.add(tok)
    for tok in ACTIVITY_GRAMMAR_WORDS:
        words.add(tok)
    if isinstance(activities, dict):
        for act in activities.values():
            if not isinstance(act, dict):
                continue
            phrases = list(act.get("aliases") or []) + [act.get("title") or ""]
            for phrase in phrases:
                for tok in normalize_text(phrase).split():
                    if CYR_RE.search(tok) and not LAT_RE.search(tok) and not any(ch.isdigit() for ch in tok):
                        words.add(tok)
    words.add("стоп")
    return json.dumps(sorted(words) + ["[unk]"], ensure_ascii=False)


def filter_grammar(grammar_json, model):
    """Оставляет в грамматике только слова, которые есть в словаре модели."""
    if not grammar_json:
        return None
    find_word = getattr(model, "vosk_model_find_word", None)
    if not callable(find_word):
        return grammar_json
    try:
        words = json.loads(grammar_json)
    except ValueError:
        return grammar_json
    kept = []
    for word in words:
        if word == "[unk]":
            kept.append(word)
            continue
        try:
            if find_word(word) >= 0:
                kept.append(word)
        except Exception:  # noqa: BLE001
            kept.append(word)
    return json.dumps(kept, ensure_ascii=False)


def make_recognizer(Model, KaldiRecognizer, model, grammar_json):
    if grammar_json:
        try:
            return KaldiRecognizer(model, 16000, grammar_json)
        except Exception as exc:  # noqa: BLE001
            log(f"Грамматика недоступна ({exc}), слушаю без ограничений словаря.")
    return KaldiRecognizer(model, 16000)


def resample_int16(raw, src_rate, dst_rate=16000):
    import numpy as np
    x = np.frombuffer(raw, dtype=np.int16).astype(np.float32)
    if len(x) == 0:
        return b""
    n_out = max(1, int(round(len(x) * dst_rate / float(src_rate))))
    xi = np.interp(np.linspace(0, len(x) - 1, n_out), np.arange(len(x)), x)
    return np.clip(xi, -32768, 32767).astype(np.int16).tobytes()


class VoiceListener:
    def __init__(self, processor, model, KaldiRecognizer, device=None, grammar_json=None, debug=False):
        self.processor = processor
        self.model = model
        self.KaldiRecognizer = KaldiRecognizer
        self.device = device
        self.grammar_json = grammar_json
        self.debug = debug
        self.recognizer = self._new_recognizer()
        self.stream = None
        self.native_rate = 16000
        self.need_resample = False
        self.device_name = "?"
        self.last_partial = ""
        self.utterance = bytearray()
        self._audio_queue = queue.Queue(maxsize=240)
        self._capture_thread = None
        self._capture_stop = None
        self._capture_blocksize = 4000
        settings = getattr(processor, "settings", None) or {}
        self._mic_setting_key = (settings.get("mic_device"), settings.get("mic_device_name"))

    def _new_recognizer(self):
        return make_recognizer(self.model, self.KaldiRecognizer, self.model, self.grammar_json)

    def open(self):
        import sounddevice as sd
        self.sd = sd
        try:
            dev = self.device
            info = sd.query_devices(dev if dev is not None else sd.default.device[0], "input")
            self.device_name = info.get("name", "?")
            stream = sd.RawInputStream(samplerate=16000, blocksize=4000, device=dev,
                                       dtype="int16", channels=1)
            stream.start()
            self.stream = stream
            self.native_rate = 16000
            self.need_resample = False
            self._capture_blocksize = 4000
            self._start_capture()
            return
        except Exception as first_error:  # noqa: BLE001
            try:
                dev = self.device if self.device is not None else sd.default.device[0]
                info = sd.query_devices(dev, "input")
                self.device_name = info.get("name", "?")
                native = int(round(info.get("default_samplerate") or 48000))
                capture_blocksize = max(1024, int(native * 0.25))
                stream = sd.RawInputStream(samplerate=native, blocksize=capture_blocksize,
                                           device=dev, dtype="int16", channels=1)
                stream.start()
                self.stream = stream
                self.native_rate = native
                self.need_resample = native != 16000
                self._capture_blocksize = capture_blocksize
                self._start_capture()
            except Exception as second_error:  # noqa: BLE001
                raise RuntimeError(
                    f"Не удалось открыть микрофон: {second_error} (первая попытка: {first_error})"
                )

    def _start_capture(self):
        self._stop_capture()
        stop_event = threading.Event()
        self._capture_stop = stop_event
        thread = threading.Thread(
            target=self._capture_loop, args=(stop_event,), name="mic-capture", daemon=True,
        )
        self._capture_thread = thread
        thread.start()

    def _stop_capture(self):
        stop_event = getattr(self, "_capture_stop", None)
        if stop_event is not None:
            stop_event.set()
        thread = getattr(self, "_capture_thread", None)
        if thread is not None and thread is not threading.current_thread():
            thread.join(timeout=2.0)
        self._capture_stop = None
        self._capture_thread = None

    def _capture_loop(self, stop_event):
        while not stop_event.is_set():
            stream = self.stream
            if stream is None:
                break
            try:
                data, _overflow = stream.read(self._capture_blocksize)
            except Exception:
                if stop_event.is_set():
                    break
                time.sleep(0.03)
                continue
            raw = bytes(data)
            if self.need_resample:
                raw = resample_int16(raw, self.native_rate, 16000)
            if not raw:
                continue
            try:
                self._audio_queue.put_nowait(raw)
            except queue.Full:
                try:
                    self._audio_queue.get_nowait()
                except queue.Empty:
                    pass
                try:
                    self._audio_queue.put_nowait(raw)
                except queue.Full:
                    pass

    def _flush_audio_queue(self):
        while True:
            try:
                self._audio_queue.get_nowait()
            except queue.Empty:
                break

    def _next_audio_block(self, timeout=0.2):
        try:
            return self._audio_queue.get(timeout=timeout)
        except queue.Empty:
            return None

    def close(self):
        self._stop_capture()
        try:
            if self.stream is not None:
                self.stream.stop()
                self.stream.close()
        except Exception:
            pass

    def _switch_input_device(self, new_device):
        """Переоткрывает поток записи на другом микрофоне (при сбое возвращает прежний)."""
        old_device = self.device
        self._stop_capture()
        old_stream, self.stream = self.stream, None
        if old_stream is not None:
            try:
                old_stream.stop()
                old_stream.close()
            except Exception:
                pass
        self.device = new_device
        try:
            self.open()
        except Exception as exc:  # noqa: BLE001
            log(f"Микрофон: не удалось открыть «{describe_audio_device(new_device, 'input')}»: {exc}")
            self.device = old_device
            try:
                self.open()
            except Exception as exc2:  # noqa: BLE001
                log(f"Микрофон: не удалось вернуть прежнее устройство: {exc2}")
                raise
            return False
        self.utterance.clear()
        self._flush_audio_queue()
        log(f"Микрофон: теперь слушаю «{self.device_name}»")
        return True

    def _maybe_switch_microphone(self):
        settings = getattr(self.processor, "settings", None) or {}
        key = (settings.get("mic_device"), settings.get("mic_device_name"))
        if key == self._mic_setting_key:
            return False
        self._mic_setting_key = key
        wanted = resolve_input_device(settings)
        if wanted == self.device:
            return False
        return self._switch_input_device(wanted)

    def _reset_after_speech(self, seconds=0.35):
        reset = getattr(self.recognizer, "Reset", None)
        if callable(reset):
            try:
                reset()
            except Exception:
                self.recognizer = self._new_recognizer()
        else:
            self.recognizer = self._new_recognizer()
        self.utterance = bytearray()
        self._flush_audio_queue()

    def _handle_text(self, text, audio=None):
        text = text.strip()
        if not text and not audio:
            return
        self.processor.reload_if_changed()
        response = self.processor.process_utterance(text, audio)
        if response:
            self._reset_after_speech()

    def run(self):
        max_utterance = 16000 * 2 * 30
        try:
            while not self.processor.stop_requested:
                if self.processor.reload_if_changed():
                    if self.processor.settings.get("use_grammar", True):
                        grammar = filter_grammar(
                            build_grammar(self.processor.games, self.processor.settings,
                                          self.processor.activities), self.model,
                        )
                        if grammar != self.grammar_json:
                            self.grammar_json = grammar
                            self.recognizer = self._new_recognizer()
                    try:
                        self._maybe_switch_microphone()
                    except Exception as exc:  # noqa: BLE001
                        log(f"Микрофон: ошибка смены устройства: {exc}")
                raw = self._next_audio_block(timeout=0.2)
                if not raw:
                    continue
                if len(self.utterance) + len(raw) > max_utterance:
                    del self.utterance[: len(self.utterance) // 2]
                self.utterance.extend(raw)
                if self.recognizer.AcceptWaveform(raw):
                    try:
                        text = json.loads(self.recognizer.Result()).get("text", "")
                    except ValueError:
                        text = ""
                    audio = bytes(self.utterance)
                    self.utterance.clear()
                    self._handle_text(text, audio)
                elif self.debug:
                    try:
                        partial = json.loads(self.recognizer.PartialResult()).get("partial", "").strip()
                    except ValueError:
                        partial = ""
                    if partial and partial != self.last_partial:
                        self.last_partial = partial
                        print(f"\r… {partial}", end="", flush=True)
        except KeyboardInterrupt:
            pass
        finally:
            self.close()


def recognize_wav(path, processor, model, KaldiRecognizer, grammar_json):
    import numpy as np
    with wave.open(str(path), "rb") as wf:
        channels = wf.getnchannels()
        width = wf.getsampwidth()
        rate = wf.getframerate()
        frames = wf.readframes(wf.getnframes())
    if width != 2:
        raise SystemExit("Ожидается WAV 16 бит.")
    data = np.frombuffer(frames, dtype=np.int16)
    if channels > 1:
        data = data.reshape(-1, channels).mean(axis=1).astype(np.int16)
    if rate != 16000:
        data = np.frombuffer(resample_int16(data.tobytes(), rate, 16000), dtype=np.int16)
    recognizer = make_recognizer(model, KaldiRecognizer, model, grammar_json)
    raw = data.tobytes()
    chunk = 4000 * 2
    utterance = bytearray()
    for i in range(0, len(raw), chunk):
        piece = raw[i:i + chunk]
        utterance.extend(piece)
        if recognizer.AcceptWaveform(piece):
            text = json.loads(recognizer.Result()).get("text", "").strip()
            audio = bytes(utterance)
            utterance.clear()
            if text:
                processor.process_utterance(text, audio)
    tail = json.loads(recognizer.FinalResult()).get("text", "").strip()
    if tail:
        processor.process_utterance(tail, bytes(utterance))


# ----------------------------------------------------------------------------
# Запись названия игры голосом (--learn-phrase) для GUI
# ----------------------------------------------------------------------------


def _learn_log(message):
    try:
        print(f"[learn {time.strftime('%H:%M:%S')}] {message}", file=sys.stderr, flush=True)
    except Exception:
        pass


def _learn_clean_phrase(raw, data):
    """Убирает из распознанной фразы кодовое слово, глаголы и служебные слова."""
    tokens = normalize_text(raw).split()
    if not tokens:
        return ""
    settings = data.get("settings") or {}
    wake_words = {normalize_text(w) for w in (settings.get("wake_words") or []) if normalize_text(w)}
    wake_all = wake_words | WAKE_EXTRA
    cp = CommandProcessor(data, dry_run=True, speaker=None)
    out = []
    for tok in tokens:
        if tok in wake_all or tok in FILLERS:
            continue
        if cp._classify_verb(tok):
            continue
        out.append(tok)
    return " ".join(out) or " ".join(tokens)


def _learn_gigaam_client(data):
    settings = data.get("settings") or {}
    if not settings.get("use_gigaam", True):
        return None
    if not (BASE_DIR / "asr_worker.py").is_file():
        return None
    client = GigaAmClient(
        model=settings.get("gigaam_model", "v3_rnnt"),
        device=settings.get("gigaam_device", "cpu"),
        idle_unload_sec=settings.get("gigaam_idle_unload_sec", 300),
        log_func=_learn_log,
    )
    if not client.start():
        return None
    return client


def _learn_make_result(data, vosk_text, audio, gigaam_client):
    vosk_norm = normalize_text(vosk_text)
    raw = vosk_norm
    by = "vosk"
    if gigaam_client is not None and audio:
        refined = gigaam_client.transcribe(audio)
        if refined:
            raw = refined
            by = "gigaam"
    phrase = _learn_clean_phrase(raw, data)
    if not phrase:
        return {"ok": False, "error": "Речь не распознана"}
    return {"ok": True, "text": phrase, "raw": raw, "vosk": vosk_norm, "by": by}


def _load_vosk_model_for_learn():
    Model, KaldiRecognizer = load_vosk()
    prev = os.getcwd()
    try:
        os.chdir(str(MODEL_DIR.parent))
        model = Model(MODEL_DIR.name)
    finally:
        os.chdir(prev)
    return model, KaldiRecognizer


def _learn_from_wav(path, data):
    """Проверка режима записи без микрофона: первый речевой сегмент WAV → Vosk + GigaAM."""
    import numpy as np
    with wave.open(str(path), "rb") as wf:
        channels, width, rate = wf.getnchannels(), wf.getsampwidth(), wf.getframerate()
        frames = wf.readframes(wf.getnframes())
    if width != 2:
        return {"ok": False, "error": "Ожидается WAV 16 бит"}
    samples = np.frombuffer(frames, dtype=np.int16)
    if channels > 1:
        samples = samples.reshape(-1, channels).mean(axis=1).astype(np.int16)
    if rate != 16000:
        samples = np.frombuffer(resample_int16(samples.tobytes(), rate, 16000), dtype=np.int16)
    raw = samples.tobytes()
    model, KaldiRecognizer = _load_vosk_model_for_learn()
    rec = make_recognizer(model, KaldiRecognizer, model, None)
    utterance = bytearray()
    vosk_text = ""
    audio = None
    chunk = 4000 * 2
    for i in range(0, len(raw), chunk):
        piece = raw[i:i + chunk]
        utterance.extend(piece)
        if rec.AcceptWaveform(piece):
            text = json.loads(rec.Result()).get("text", "").strip()
            if text:
                vosk_text = text
                audio = bytes(utterance)
                break
            utterance.clear()
    if audio is None:
        tail = json.loads(rec.FinalResult()).get("text", "").strip()
        if tail:
            vosk_text = tail
            audio = bytes(utterance)
    if not audio:
        return {"ok": False, "error": "Речь не распознана"}
    giga = _learn_gigaam_client(data)
    try:
        return _learn_make_result(data, vosk_text, audio, giga)
    finally:
        if giga is not None:
            giga.close()


def learn_phrase(data, max_seconds=8.0, device=None):
    """Записывает одну фразу с микрофона и возвращает распознанное название игры."""
    settings = data.get("settings") or {}
    if device is None:
        device = resolve_input_device(settings)
    try:
        import sounddevice as sd
    except Exception as exc:  # noqa: BLE001
        return {"ok": False, "error": f"sounddevice недоступен: {exc}"}
    model, KaldiRecognizer = _load_vosk_model_for_learn()
    giga = _learn_gigaam_client(data)
    stream = None
    try:
        try:
            stream = sd.RawInputStream(samplerate=16000, blocksize=4000, device=device,
                                       dtype="int16", channels=1)
            stream.start()
            native = 16000
            need_rs = False
        except Exception:
            dev = device if device is not None else sd.default.device[0]
            info = sd.query_devices(dev, "input")
            native = int(round(info.get("default_samplerate") or 48000)) or 48000
            stream = sd.RawInputStream(samplerate=native, blocksize=max(1024, int(native * 0.25)),
                                       device=dev, dtype="int16", channels=1)
            stream.start()
            need_rs = native != 16000
        rec = make_recognizer(model, KaldiRecognizer, model, None)
        utterance = bytearray()
        vosk_text = ""
        audio = None
        deadline = time.time() + max(1.5, float(max_seconds))
        while time.time() < deadline:
            block, _overflow = stream.read(4000)
            raw = bytes(block)
            if need_rs:
                raw = resample_int16(raw, native, 16000)
            utterance.extend(raw)
            if rec.AcceptWaveform(raw):
                text = json.loads(rec.Result()).get("text", "").strip()
                if text:
                    vosk_text = text
                    audio = bytes(utterance)
                    break
                utterance.clear()
        if audio is None:
            tail = json.loads(rec.FinalResult()).get("text", "").strip()
            if tail and utterance:
                vosk_text = tail
                audio = bytes(utterance)
        _learn_log(f"vosk={vosk_text!r}, audio={len(audio or b'')} bytes, gigaam={'да' if giga else 'нет'}")
        if not audio:
            return {"ok": False, "error": "Речь не распознана — попробуйте ещё раз"}
        return _learn_make_result(data, vosk_text, audio, giga)
    except Exception as exc:  # noqa: BLE001
        _learn_log(f"ошибка: {exc}")
        return {"ok": False, "error": f"Не удалось записать: {exc}"}
    finally:
        if stream is not None:
            try:
                stream.stop()
                stream.close()
            except Exception:
                pass
        if giga is not None:
            try:
                giga.close()
            except Exception:
                pass


# ----------------------------------------------------------------------------
# Вывод списка игр и CLI
# ----------------------------------------------------------------------------


def print_games(data):
    games = data["games"]
    running = set()
    for key, game in games.items():
        if game.get("installed") is not False and find_game_processes(game):
            running.add(key)
    for key, game in games.items():
        if game.get("installed") is False:
            status = "не установлена"
        elif key in running:
            status = "ЗАПУЩЕНА"
        else:
            status = "установлена"
        aliases = [a for a in all_aliases(key, game) if CYR_RE.search(a)][:4]
        print(f"- {game.get('title', key)} [{status}] — {key}")
        if aliases:
            print("    " + ", ".join(aliases))
    installed = sum(1 for g in games.values() if g.get("installed", True))
    print(f"Всего игр: {len(games)}, установлено: {installed}")


def run_text_mode(processor):
    print("Текстовый режим. Введите команду (например: запусти майнкрафт). Для выхода — выход.")
    while not processor.stop_requested:
        try:
            line = input("> ").strip()
        except (EOFError, KeyboardInterrupt):
            break
        if not line:
            continue
        processor.process(line)


def run_voice_mode(processor, model, KaldiRecognizer, device, debug):
    grammar_json = None
    if processor.settings.get("use_grammar", True):
        grammar_json = filter_grammar(
            build_grammar(processor.games, processor.settings, processor.activities), model,
        )
    processor.enable_file_watch()
    listener = VoiceListener(processor, model, KaldiRecognizer, device=device,
                             grammar_json=grammar_json, debug=debug)
    try:
        listener.open()
    except Exception as exc:  # noqa: BLE001
        print(str(exc))
        print("Проверьте микрофон в настройках Windows или выберите устройство ключом --device N.")
        return 1
    try:
        processor.restore_timers()
    except Exception as exc:  # noqa: BLE001
        log(f"Не удалось восстановить таймеры: {exc}")
    installed = sum(1 for g in processor.games.values() if g.get("installed", True))
    wake = ", ".join(processor.settings.get("wake_words") or [])
    print("=" * 64)
    print(f"Голосовое управление играми запущено. Игр в списке: {len(processor.games)} (установлено {installed}).")
    print(f"Микрофон: {listener.device_name}")
    out_device = resolve_output_device(processor.settings)
    if out_device is not None:
        print(f"Вывод звука: {describe_audio_device(out_device, 'output')}")
    if getattr(processor, "gigaam", None) is not None:
        print(f"Распознавание: Vosk + {processor.gigaam.describe()}")
    else:
        print("Распознавание: только Vosk (GigaAM выключена)")
    if processor.llm_enabled and processor.llm is not None:
        print(f"Понимание команд: локальная LLM {processor.llm.model} (Ollama) + правила")
    else:
        print("Понимание команд: правила (LLM выключена или недоступна)")
    if processor.speaker is not None:
        voice = processor.speaker.describe() if hasattr(processor.speaker, "describe") else "SAPI"
        print(f"Голос: {voice}")
    print(f"Кодовое слово: {wake or 'нет'} (обязательно: {'да' if processor.settings.get('require_wake_word') else 'нет'})")
    if processor.settings.get("standby_mode", True):
        how = "кодовое слово"
        if processor.settings.get("standby_wake_on_command", False) and not processor.settings.get("require_wake_word"):
            how += " или команда (запусти/закрой…)"
        print(f"Режим ожидания: просыпаюсь на {how}; после команды снова засыпаю")
    else:
        print("Режим ожидания выключен: реагирую на команды в любой речи")
    wake_example = (processor.settings.get("wake_words") or ["Джарвис"])[0]
    wake_example = str(wake_example).strip().capitalize() or "Джарвис"
    print(f"Например: «{wake_example}, запусти дедлок» или «{wake_example}, закрой дедлок». "
          f"Выход: «{wake_example}, выход» / Ctrl+C.")
    print("=" * 64)
    log("Слушаю голосовые команды...")
    listener.run()
    return 0


SILERO_VOICES = ("baya", "kseniya", "xenia", "aidar", "eugene")
CLONE_VENV_PYTHON = BASE_DIR / ".venv_voiceclone" / "Scripts" / "python.exe"
CLONE_WORKER = BASE_DIR / "clone_tts_worker.py"
VOICES_DIR = BASE_DIR / "models" / "voices"


def list_custom_voices():
    """Пользовательские голоса из models\\voices: [(id, kind, name)] — клоны XTTS и голоса Piper."""
    out = []
    if not VOICES_DIR.is_dir():
        return out
    try:
        entries = sorted(VOICES_DIR.iterdir(), key=lambda p: p.name.lower())
    except OSError:
        return out
    for entry in entries:
        name = entry.name
        if entry.is_dir():
            if (entry / "reference.wav").is_file():
                out.append((f"clone:{name}", "clone", name))
        else:
            low = entry.name.lower()
            if low.endswith(".onnx") and entry.with_name(entry.name + ".json").is_file():
                out.append((f"piper:{entry.stem}", "piper", entry.stem))
            elif low.endswith(".wav"):
                out.append((f"clone:{entry.stem}", "clone", entry.stem))
    return out


def is_custom_voice(voice):
    v = str(voice or "").strip()
    return v.startswith("clone:") or v.startswith("piper:")


def custom_voice_available(voice):
    v = str(voice or "").strip()
    if not v or v in SILERO_VOICES:
        return False
    name = v.split(":", 1)[1] if ":" in v else v
    if not name:
        return False
    if (VOICES_DIR / name / "reference.wav").is_file() or (VOICES_DIR / f"{name}.wav").is_file():
        return True
    if (VOICES_DIR / f"{name}.onnx").is_file() and (VOICES_DIR / f"{name}.onnx.json").is_file():
        return True
    return False


def make_speaker(settings, args):
    if args.no_say or args.dry_run or args.cmd or args.wav or not settings.get("voice_reply", True):
        return None
    engine = str(settings.get("tts_engine", "auto") or "auto").lower()
    if engine in ("off", "none", "нет"):
        return None
    volume = clamp_tts_volume(settings.get("tts_volume", 1.0))
    output_device = resolve_output_device(settings)
    sapi = Speaker(enabled=True, rate=settings.get("speech_rate", 1), volume=volume,
                   output_device=output_device)
    if engine == "sapi":
        return sapi
    voice = str(settings.get("tts_voice", "baya") or "baya").strip()
    rate = settings.get("tts_rate", 1.0)
    idle_sec = settings.get("tts_idle_unload_sec", 600)
    if voice not in SILERO_VOICES and (is_custom_voice(voice) or custom_voice_available(voice)):
        name = voice.split(":", 1)[1] if ":" in voice else voice
        canonical = None
        for vid, _kind, _n in list_custom_voices():
            if vid == voice or vid.split(":", 1)[1] == name:
                canonical = vid
                break
        if (canonical and custom_voice_available(canonical)
                and CLONE_WORKER.is_file() and CLONE_VENV_PYTHON.is_file()):
            local = LocalTtsClient(
                voice=canonical, rate=rate, volume=volume, idle_unload_sec=idle_sec, log_func=log,
                worker_script="clone_tts_worker.py", python_exe=CLONE_VENV_PYTHON,
                engine_label="Нейроголос (клон XTTS/Piper)", log_name="tts_clone_worker.log",
                timeout=150.0, output_device=output_device,
            )
            if local.start():
                log(f"Голос: {local.describe()}")
                gender = resolve_speech_gender(settings)
                log(f"Склонение ответов: {GENDER_LABELS_RU.get(gender, gender)}")
                threading.Thread(target=local.preload, daemon=True).start()
                return FallbackSpeaker(local, sapi, log)
            log("TTS: воркер пользовательских голосов не запустился — использую Silero/SAPI")
        else:
            log(f"TTS: голос «{voice}» не найден или нет .venv_voiceclone — использую Silero baya")
        voice = "baya"
    silero_voice = voice if voice in SILERO_VOICES else "baya"
    if (BASE_DIR / "tts_worker.py").is_file():
        local = LocalTtsClient(
            voice=silero_voice,
            rate=rate,
            volume=volume,
            idle_unload_sec=idle_sec,
            log_func=log,
            engine_label="Silero TTS",
            output_device=output_device,
        )
        if local.start():
            log(f"Голос: {local.describe()}")
            gender = resolve_speech_gender(settings)
            log(f"Склонение ответов: {GENDER_LABELS_RU.get(gender, gender)}")
            threading.Thread(target=local.preload, daemon=True).start()
            return FallbackSpeaker(local, sapi, log)
        log("TTS: локальный голос не запустился, использую SAPI")
    return sapi


def record_voice_sample(path, seconds=12.0, device=None):
    """Записывает образец голоса с микрофона в WAV (моно, 16 бит) для клонирования."""
    import numpy as np
    if device is None:
        try:
            settings = (load_games_file(create=True) or {}).get("settings") or {}
            device = resolve_input_device(settings)
        except Exception:
            device = None
    try:
        import sounddevice as sd
    except Exception as exc:  # noqa: BLE001
        return {"ok": False, "error": f"sounddevice недоступен: {exc}"}
    target = Path(path)
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        return {"ok": False, "error": f"Не удалось создать папку: {exc}"}
    seconds = max(1.0, float(seconds or 12.0))
    stream = None
    try:
        dev = device if device is not None else sd.default.device[0]
        info = sd.query_devices(dev, "input")
        rate = int(round(info.get("default_samplerate") or 48000)) or 48000
        stream = sd.RawInputStream(samplerate=rate, blocksize=int(rate * 0.25), device=dev,
                                   dtype="int16", channels=1)
        stream.start()
        frames = []
        deadline = time.time() + seconds
        while time.time() < deadline:
            data, _overflow = stream.read(int(rate * 0.25))
            frames.append(bytes(data))
        raw = b"".join(frames)
    except Exception as exc:  # noqa: BLE001
        return {"ok": False, "error": f"Не удалось записать с микрофона: {exc}"}
    finally:
        if stream is not None:
            try:
                stream.stop()
                stream.close()
            except Exception:
                pass
    samples = np.frombuffer(raw, dtype=np.int16)
    if samples.size < rate // 2:
        return {"ok": False, "error": "Слишком короткая запись"}
    peak = int(np.abs(samples).max()) if samples.size else 0
    if peak < 200:
        return {"ok": False, "error": "Микрофон молчит — проверьте устройство ввода"}
    thresh = max(120, int(peak * 0.04))
    idx = np.where(np.abs(samples) > thresh)[0]
    if idx.size:
        pad = int(rate * 0.2)
        start = max(0, int(idx[0]) - pad)
        end = min(samples.size, int(idx[-1]) + pad)
        samples = samples[start:end]
    raw = samples.astype(np.int16).tobytes()
    try:
        with wave.open(str(target), "wb") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(rate)
            wf.writeframes(raw)
    except OSError as exc:
        return {"ok": False, "error": f"Не удалось сохранить WAV: {exc}"}
    duration = round(len(raw) / 2.0 / rate, 2)
    return {"ok": True, "path": str(target), "duration": duration, "samplerate": rate}


def main(argv=None):
    setup_console()
    parser = argparse.ArgumentParser(description="Голосовое управление играми (запуск и закрытие по командам)")
    parser.add_argument("--list", action="store_true", help="показать игры и выйти")
    parser.add_argument("--rescan", action="store_true", help="заново найти игры и обновить games.json")
    parser.add_argument("--cmd", metavar="ФРАЗА", help="выполнить одну команду и выйти")
    parser.add_argument("--wav", metavar="ФАЙЛ", help="распознать команды из WAV (16 кГц моно) и выполнить")
    parser.add_argument("--text", action="store_true", help="режим ввода команд с клавиатуры")
    parser.add_argument("--dry-run", action="store_true", help="только показать, что программа сделала бы")
    parser.add_argument("--no-say", action="store_true", help="не озвучивать ответы голосом")
    parser.add_argument("--device", type=int, default=None, help="номер устройства ввода (см. --list-devices)")
    parser.add_argument("--list-devices", "--devices", action="store_true", help="показать устройства ввода звука")
    parser.add_argument("--debug", action="store_true", help="показывать промежуточный текст распознавания")
    parser.add_argument("--no-gigaam", action="store_true", help="не использовать GigaAM (только Vosk)")
    parser.add_argument("--no-llm", action="store_true", help="не использовать локальную LLM (только правила)")
    parser.add_argument("--gigaam-device", choices=["cpu", "cuda", "auto"], default=None,
                        help="устройство GigaAM (по умолчанию из games.json: cpu)")
    parser.add_argument("--no-standby", action="store_true",
                        help="не использовать режим ожидания (реагировать на любые команды)")
    parser.add_argument("--learn-phrase", action="store_true",
                        help="записать название игры голосом (Vosk+GigaAM), вывести JSON и выйти (для GUI)")
    parser.add_argument("--learn-seconds", type=float, default=8.0,
                        help="сколько максимум секунд слушать в --learn-phrase")
    parser.add_argument("--learn-wav", metavar="ФАЙЛ",
                        help="проверка --learn-phrase без микрофона: распознать первый речевой сегмент WAV")
    parser.add_argument("--record-sample", metavar="WAV",
                        help="записать образец голоса в WAV для клонирования (для GUI)")
    parser.add_argument("--record-seconds", type=float, default=12.0,
                        help="длительность записи образца голоса, сек")
    args = parser.parse_args(argv)

    if args.record_sample:
        try:
            rec_result = record_voice_sample(args.record_sample, seconds=args.record_seconds, device=args.device)
        except Exception as exc:  # noqa: BLE001
            rec_result = {"ok": False, "error": str(exc)}
        print(json.dumps(rec_result, ensure_ascii=False), flush=True)
        return 0 if rec_result.get("ok") else 1

    if args.learn_phrase or args.learn_wav:
        try:
            learn_data = load_games_file(create=True)
            if args.learn_wav:
                learn_result = _learn_from_wav(args.learn_wav, learn_data)
            else:
                learn_result = learn_phrase(learn_data, max_seconds=args.learn_seconds, device=args.device)
        except Exception as exc:  # noqa: BLE001
            learn_result = {"ok": False, "error": str(exc)}
        print(json.dumps(learn_result, ensure_ascii=False), flush=True)
        return 0 if learn_result.get("ok") else 1

    if args.list_devices:
        info = list_audio_devices()
        if not info.get("ok"):
            print(info.get("error") or "Не удалось получить список устройств.")
            return 1

        def print_group(title, items):
            print(title)
            for item in items:
                mark = " *" if item.get("is_default") else ""
                print(f"  [{item['index']}] {item['name']} — {item['hostapi']}{mark}")

        print_group("Микрофоны (вход):", info["inputs"])
        print_group("Наушники / колонки (выход):", info["outputs"])
        data_now = load_games_file(create=False) or {}
        s_now = data_now.get("settings") or {}
        mic_now = s_now.get("mic_device_name") or s_now.get("mic_device") or "по умолчанию"
        out_now = s_now.get("output_device_name") or s_now.get("output_device") or "по умолчанию"
        print(f"В games.json: микрофон — {mic_now}, вывод — {out_now}.")
        print("(* — системное устройство по умолчанию; выбор — в окне «Настройки и запуск» → «Звук»)")
        return 0

    session_files_snapshot = snapshot_session_files()
    data, was_empty = load_or_create_games()
    log(f"Игр найдено: {len(data['games'])}")
    settings = data["settings"]
    if args.rescan:
        fresh = discover_all()
        merge_games(data, fresh)
        save_json(GAMES_FILE, data)
        installed = sum(1 for g in data["games"].values() if g.get("installed", True))
        print(f"Список игр обновлён: всего {len(data['games'])}, установлено {installed}. Файл: {GAMES_FILE}")
        return 0
    if args.list:
        print_games(data)
        return 0

    need_voice = not (args.cmd or args.text or args.wav)
    device = args.device if args.device is not None else resolve_input_device(settings)
    standby_was = settings.get("standby_mode", True)
    if args.no_standby:
        settings["standby_mode"] = False
    speaker = make_speaker(settings, args)
    processor = CommandProcessor(data, dry_run=args.dry_run, speaker=speaker)
    processor._session_file_snapshots = session_files_snapshot

    if settings.get("use_llm", True) and not args.no_llm:
        try:
            import llm_ollama
            base_url = settings.get("ollama_url") or llm_ollama.DEFAULT_BASE_URL
            model_name = settings.get("ollama_model") or llm_ollama.DEFAULT_MODEL
            was_running = llm_ollama.is_server_running(base_url)
            if settings.get("ollama_autostart", True):
                if not llm_ollama.ensure_server(BASE_DIR, base_url=base_url, log=log, wait_sec=25):
                    log("LLM: сервер Ollama не отвечает")
            if not was_running and llm_ollama.is_server_running(base_url):
                processor._ollama_started = True
            client = llm_ollama.OllamaLLM(
                base_url=base_url, model=model_name,
                timeout=float(settings.get("ollama_timeout_sec", 20)),
                keep_alive=settings.get("ollama_keep_alive", "3m"), log=log,
            )
            if client.available():
                processor.llm = client
                processor.llm_enabled = True
                log(f"LLM: {model_name} через Ollama готова")
            else:
                log(f"LLM: модель {model_name} недоступна в Ollama — работаю по правилам")
        except Exception as exc:  # noqa: BLE001
            log(f"LLM недоступна: {exc}")

    if (need_voice or args.wav) and settings.get("use_gigaam", True) and not args.no_gigaam:
        gigaam_device = args.gigaam_device or settings.get("gigaam_device", "cpu")
        client = GigaAmClient(
            model=settings.get("gigaam_model", "v3_rnnt"),
            device=gigaam_device,
            idle_unload_sec=settings.get("gigaam_idle_unload_sec", 300),
            log_func=log,
        )
        processor.gigaam = client
        client.start()

    try:
        if args.cmd:
            resp = processor.process(args.cmd)
            if resp is None:
                print("Команда не распознана.")
            return 0
        if args.text:
            run_text_mode(processor)
            return 0

        Model, KaldiRecognizer = load_vosk()
        prev_cwd = os.getcwd()
        try:
            os.chdir(str(MODEL_DIR.parent))
            model = Model(MODEL_DIR.name)
        finally:
            os.chdir(prev_cwd)
        if args.wav:
            grammar_json = build_grammar(processor.games, processor.settings, processor.activities) \
                if processor.settings.get("use_grammar", True) else None
            if grammar_json:
                grammar_json = filter_grammar(grammar_json, model)
            recognize_wav(args.wav, processor, model, KaldiRecognizer, grammar_json)
            return 0
        if need_voice:
            return run_voice_mode(processor, model, KaldiRecognizer, device, args.debug)
    except KeyboardInterrupt:
        log("Остановлено пользователем.")
        return 0
    finally:
        if args.no_standby:
            settings["standby_mode"] = standby_was
        if speaker is not None and hasattr(speaker, "close"):
            try:
                speaker.close()
            except Exception:
                pass
        if processor.gigaam is not None:
            try:
                processor.gigaam.close()
            except Exception:
                pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
