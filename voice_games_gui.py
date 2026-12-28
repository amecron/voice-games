# -*- coding: utf-8 -*-
"""Настольное приложение (Tkinter) для управления голосовым управлением играми."""

import json
import os
import queue
import re
import shlex
import shutil
import subprocess
import sys
import threading
import time
import wave
from datetime import datetime
from pathlib import Path

import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog, ttk

try:
    import voice_games as vg
    VG_IMPORT_ERROR = None
except Exception as exc:  # noqa: BLE001
    vg = None
    VG_IMPORT_ERROR = exc

THIS_DIR = Path(__file__).resolve().parent
if vg is not None:
    BASE_DIR = Path(vg.BASE_DIR)
    DEFAULT_GAMES_FILE = Path(vg.GAMES_FILE)
else:
    BASE_DIR = THIS_DIR
    DEFAULT_GAMES_FILE = THIS_DIR / "games.json"

ENV_GAMES_FILE = (os.environ.get("VOICE_GAMES_FILE") or "").strip()
GAMES_FILE = Path(ENV_GAMES_FILE) if ENV_GAMES_FILE else DEFAULT_GAMES_FILE
USE_ENV_FILE = bool(ENV_GAMES_FILE)
VOICES_DIR = BASE_DIR / "models" / "voices"

IS_WINDOWS = os.name == "nt"
CREATE_NO_WINDOW = 0x08000000

MAX_LOG_LINES = 1500
TTS_CHECK_TIMEOUT = 30.0
VOICECLONE_CHECK_TIMEOUT = 120.0
RECORD_SAMPLE_TIMEOUT = 45.0
RECORD_SAMPLE_SECONDS = 12
WAV_MIN_SECONDS = 3.0
WAV_RECOMMENDED_MIN = 6.0
WAV_RECOMMENDED_MAX = 30.0
LEARN_PHRASE_TIMEOUT = 30.0
ALIAS_BUTTON_TEXT = "🎤 Записать голосом"
ALIAS_BUTTON_BUSY_TEXT = "● Слушаю…"
VOICE_RECORD_BUTTON_TEXT = "🎤 Записать голос"
VOICE_RECORD_BUSY_TEXT = "● Идёт запись…"
VOICE_CHECK_BUTTON_TEXT = "Проверить голос"
VOICE_CHECK_BUSY_TEXT = "Проверяю…"
VOICE_HINT_TEXT = (
    "Свой голос: нажмите „Записать голос“ и говорите 12 секунд (или добавьте WAV 6–30 с — клон XTTS). "
    "Голоса Piper (.onnx + .onnx.json) можно скачать с huggingface.co/rhasspy/piper-voices и добавить кнопкой. "
    "Используйте только свой голос или голоса с разрешением."
)
VOICE_NAME_RE = re.compile(r"^[a-z0-9_-]{1,40}$")
VOICE_NAME_SKIP_TOKENS = {
    "ru", "en", "de", "fr", "es", "it", "pl", "pt", "tr", "uk", "kk", "vi", "zh", "ar",
    "nl", "cs", "fa", "hi", "ja", "ko", "sv", "da", "no", "fi",
    "x_low", "xlow", "low", "medium", "high", "xhigh", "x_high", "piper",
}

# Тёмная палитра
BG = "#0b0d10"
CARD = "#14171c"
FIELD = "#0f1216"
INPUT_BG = "#1a1e25"
BORDER = "#2a303a"
TEXT = "#e7ebf0"
HEADING = "#f2f5f9"
TEXT_MUTED = "#8b95a5"
TEXT_FAINT = "#69737f"
ACCENT = "#3f74ff"
ACCENT_HOVER = "#5b88ff"
ACCENT_PRESSED = "#2f5fe0"
ACCENT_DISABLED = "#27344d"
ACCENT_TEXT = "#82a8ff"
SELECT_BG = "#2d4a7a"
SELECT_FG = "#ffffff"
HOVER = "#25324d"
DANGER = "#c94a4a"
DANGER_HOVER = "#d95d5d"
DANGER_PRESSED = "#a93b3b"
DANGER_DISABLED = "#4a2b2e"
SUCCESS = "#3fb950"
WARNING = "#d29922"
BTN_BG = "#222933"
BTN_PRESSED = "#2b3a58"
BTN_DISABLED = "#161a20"
BTN_FG_DISABLED = "#5a6574"
TREE_BG = "#101318"
TREE_HEAD_BG = "#1b2029"
TREE_HEAD_FG = "#cfd8e3"
TAB_IDLE = "#12161c"
TAB_ACTIVE = "#181d26"
TAB_SELECTED = "#1c2330"
SCROLL_BG = "#2a303a"
SCROLL_HOVER = "#3a4351"
SCROLL_PRESSED = "#4b586c"
LOG_BG = "#06080b"
LOG_FG = "#c9d4e2"
LOG_DIM = "#5f6c7e"
LOG_HEADER_BG = "#0d1116"
FONT = "Segoe UI"
MONO = "Consolas"

LAUNCH_TYPES = [
    ("exe", "Файл программы (.exe)"),
    ("steam", "Steam (ID)"),
    ("url", "Ссылка (URL / протокол)"),
]
TTS_ENGINES = [
    ("auto", "Авто (Silero, при сбое SAPI)"),
    ("local", "Silero (локальный)"),
    ("sapi", "SAPI (История Windows)"),
    ("off", "Без озвучки"),
]
TTS_VOICES = [
    ("baya", "baya (женский)"),
    ("kseniya", "kseniya (женский)"),
    ("xenia", "xenia (женский)"),
    ("aidar", "aidar (мужской)"),
    ("eugene", "eugene (мужской)"),
]
SPEECH_GENDERS = [
    ("auto", "Авто (по голосу)"),
    ("male", "Мужской"),
    ("female", "Женский"),
    ("neutral", "Нейтральный"),
]
SOURCE_LABELS = {
    "steam": "Steam",
    "epic": "Epic Games",
    "gog": "GOG",
    "ea": "EA / Origin",
    "ubisoft": "Ubisoft Connect",
    "battlenet": "Battle.net",
    "rockstar": "Rockstar Games",
    "xbox": "Xbox",
    "riot": "Riot",
    "manual": "Вручную",
    "hoyoplay": "HoYoPlay",
    "kuro": "Kuro",
    "other": "Другие игры",
    "music": "Музыка",
}

DEFAULT_CATEGORY_NAMES = [
    "гачи", "рогалики", "метроидвании", "батл-рояль", "MOBA", "сюжетные",
    "шутеры", "экшены", "хорроры", "выживание", "кооператив", "песочница",
    "VR", "головоломки", "гонки", "файтинги", "стратегии", "симуляторы",
    "РПГ", "инди", "аркады", "спортивные",
]

GUI_DEFAULT_SETTINGS = {
    "wake_words": ["джарвис"],
    "require_wake_word": False,
    "standby_mode": True,
    "standby_wake_on_command": False,
    "standby_awake_sec": 30,
    "wake_ack": "Слушаю",
    "auto_listen": True,
    "ignored_keys": [],
    "voice_reply": True,
    "use_gigaam": True,
    "use_llm": True,
    "tts_engine": "auto",
    "tts_voice": "baya",
    "tts_rate": 1.0,
    "tts_volume": 1.0,
    "speech_gender": "auto",
    "close_timeout_sec": 5,
    "mic_device": None,
    "mic_device_name": "",
    "output_device": None,
    "output_device_name": "",
}

AUDIO_DEFAULT_LABEL = "По умолчанию (как в Windows)"

TRANSLIT = {
    "а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ё": "e",
    "ж": "zh", "з": "z", "и": "i", "й": "y", "к": "k", "л": "l", "м": "m",
    "н": "n", "о": "o", "п": "p", "р": "r", "с": "s", "т": "t", "у": "u",
    "ф": "f", "х": "h", "ц": "c", "ч": "ch", "ш": "sh", "щ": "sch",
    "ъ": "", "ы": "y", "ь": "", "э": "e", "ю": "yu", "я": "ya",
}


def _stdout(message):
    stream = sys.stdout
    if stream is None:
        return
    try:
        print(message, flush=True)
    except Exception:  # noqa: BLE001
        pass


def _now_str():
    return datetime.now().strftime("%H:%M:%S")


def apply_dark_titlebar(window):
    """Просит Windows нарисовать тёмную строку заголовка (не критично, ошибки глотаем)."""
    if not IS_WINDOWS:
        return False
    try:
        import ctypes
        from ctypes import wintypes

        window.update_idletasks()
        user32 = ctypes.windll.user32
        user32.GetParent.argtypes = [wintypes.HWND]
        user32.GetParent.restype = wintypes.HWND
        hwnd = user32.GetParent(window.winfo_id())
        if not hwnd:
            hwnd = wintypes.HWND(window.winfo_id())
        dwmapi = ctypes.windll.dwmapi
        dwmapi.DwmSetWindowAttribute.argtypes = [
            wintypes.HWND, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD,
        ]
        dwmapi.DwmSetWindowAttribute.restype = ctypes.c_long
        value = ctypes.c_int(1)
        size = ctypes.sizeof(value)
        results = []
        for attribute in (20, 19):
            try:
                results.append(dwmapi.DwmSetWindowAttribute(
                    hwnd, attribute, ctypes.byref(value), size,
                ))
            except Exception:  # noqa: BLE001
                pass
        return 0 in results
    except Exception:  # noqa: BLE001
        return False


def _extract_json_object(text):
    """Ищет последний корректный JSON-объект в строке."""
    decoder = json.JSONDecoder()
    starts = [index for index, char in enumerate(text) if char == "{"]
    for start in reversed(starts):
        try:
            obj, _end = decoder.raw_decode(text[start:])
        except ValueError:
            continue
        if isinstance(obj, dict):
            return obj
    return None


def parse_last_json_object(stdout_text):
    """Возвращает последний JSON-объект из stdout (строка целиком или поиск в тексте)."""
    raw = str(stdout_text or "")
    lines = [line.strip() for line in raw.splitlines() if line.strip()]
    for candidate in reversed(lines):
        try:
            obj = json.loads(candidate)
        except ValueError:
            obj = None
        if isinstance(obj, dict):
            return obj
    return _extract_json_object(raw)


def parse_record_sample_output(stdout_text):
    """Разбирает stdout `voice_games.py --record-sample`.

    Возвращает (path, error): path — путь к записанному WAV или None,
    error — текст ошибки или None.
    """
    payload = parse_last_json_object(stdout_text)
    if payload is None:
        return None, "пустой или некорректный ответ записи"
    if not payload.get("ok"):
        error = payload.get("error")
        error_text = str(error).strip() if error else ""
        return None, error_text or "запись не удалась"
    path = str(payload.get("path") or "").strip()
    if not path:
        return None, "в ответе записи нет пути к файлу"
    return path, None


def parse_learn_phrase_output(stdout_text):
    """Разбирает stdout `voice_games.py --learn-phrase`.

    Возвращает (text, error): text — распознанная фраза или None,
    error — текст ошибки или None.
    """
    payload = parse_last_json_object(stdout_text)
    if payload is None:
        return None, "пустой или некорректный ответ распознавания"
    if not payload.get("ok"):
        error = payload.get("error")
        error_text = str(error).strip() if error else ""
        return None, error_text or "распознавание не удалось"
    text = re.sub(r"\s+", " ", str(payload.get("text") or "")).strip()
    if not text:
        return None, "распознана пустая фраза"
    return text, None


def validate_voice_name(raw):
    """Проверяет имя пользовательского голоса. Возвращает (name, error)."""
    name = str(raw or "").strip().lower()
    if not name:
        return None, "Имя голоса не может быть пустым."
    if not VOICE_NAME_RE.match(name):
        return (
            None,
            "Недопустимое имя голоса. Можно использовать латиницу (a–z), цифры, «_» и «-», до 40 символов. "
            "Пример: myvoice",
        )
    return name, None


def suggest_voice_name(stem):
    """Предлагает имя голоса из имени файла (ru_RU-dmitri-medium → dmitri)."""
    cleaned = re.sub(r"[^a-z0-9_-]+", "_", str(stem or "").lower())
    cleaned = re.sub(r"_+", "_", cleaned).strip("_-")
    for part in re.split(r"[_\-]+", cleaned):
        if not part or part in VOICE_NAME_SKIP_TOKENS or part.isdigit():
            continue
        if len(part) >= 2:
            return part[:40]
    if cleaned:
        candidate = cleaned[:40].strip("_-")
        if candidate and VOICE_NAME_RE.match(candidate):
            return candidate
    return "myvoice"


def read_wav_duration(path):
    """Читает WAV через модуль wave. Возвращает (duration, error)."""
    try:
        with wave.open(str(path), "rb") as wf:
            frames = wf.getnframes()
            rate = wf.getframerate()
        if rate <= 0:
            return None, "некорректная частота дискретизации"
        duration = frames / float(rate)
    except wave.Error as exc:
        return None, f"файл не является WAV: {exc}"
    except Exception as exc:  # noqa: BLE001
        return None, f"не удалось прочитать WAV: {exc}"
    if duration <= 0:
        return None, "пустой WAV"
    return duration, None


def split_voice_id(value):
    """Делит id голоса на (kind, name): clone:имя, piper:имя или silero."""
    raw = str(value or "").strip()
    low = raw.lower()
    for prefix in ("clone:", "piper:"):
        if low.startswith(prefix):
            return prefix[:-1], raw[len(prefix):].strip()
    return "silero", raw


def _find_reference_in_folder(folder):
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


def _find_onnx_config(onnx_path):
    onnx_path = Path(onnx_path)
    direct = onnx_path.with_name(onnx_path.name + ".json")
    if direct.is_file():
        return direct
    wanted = (onnx_path.name + ".json").lower()
    try:
        for sibling in onnx_path.parent.iterdir():
            if sibling.is_file() and sibling.name.lower() == wanted:
                return sibling
    except OSError:
        pass
    return None


def scan_user_voices(voices_dir=None):
    """Сканирует models\\voices: клоны XTTS и голоса Piper."""
    vdir = Path(voices_dir) if voices_dir is not None else VOICES_DIR
    entries = []
    if not vdir.is_dir():
        return entries
    try:
        children = sorted(vdir.iterdir(), key=lambda p: p.name.lower())
    except OSError:
        return entries
    seen = set()
    folder_names = set()
    for child in children:
        try:
            if not child.is_dir():
                continue
        except OSError:
            continue
        ref = _find_reference_in_folder(child)
        if ref is None:
            continue
        value = f"clone:{child.name}"
        if value.lower() in seen:
            continue
        seen.add(value.lower())
        folder_names.add(child.name.lower())
        entries.append({
            "value": value,
            "label": f"{child.name} — клон (XTTS)",
            "kind": "clone",
            "name": child.name,
            "paths": [ref],
        })
    for child in children:
        try:
            if not child.is_file():
                continue
        except OSError:
            continue
        low = child.name.lower()
        if low.endswith(".wav"):
            stem = child.name[:-4]
            if not stem or stem.lower() == "reference":
                continue
            if stem.lower() in folder_names:
                continue
            value = f"clone:{stem}"
            if value.lower() in seen:
                continue
            seen.add(value.lower())
            entries.append({
                "value": value,
                "label": f"{stem} — клон (XTTS)",
                "kind": "clone",
                "name": stem,
                "paths": [child],
            })
        elif low.endswith(".onnx"):
            stem = child.name[:-5]
            if not stem:
                continue
            config = _find_onnx_config(child)
            if config is None:
                continue
            value = f"piper:{stem}"
            if value.lower() in seen:
                continue
            seen.add(value.lower())
            entries.append({
                "value": value,
                "label": f"{stem} — Piper",
                "kind": "piper",
                "name": stem,
                "paths": [child, config],
            })
    entries.sort(key=lambda e: (0 if e["kind"] == "clone" else 1, e["name"].lower()))
    return entries


def build_voice_entries(voices_dir=None):
    """Полный список голосов: базовые Silero + пользовательские из models\\voices."""
    entries = [
        {"value": val, "label": label, "kind": "silero", "name": val, "paths": []}
        for val, label in TTS_VOICES
    ]
    entries.extend(scan_user_voices(voices_dir))
    return entries


def delete_user_voice(value, voices_dir=None):
    """Удаляет файлы пользовательского голоса из models\\voices. Возвращает (ok, message)."""
    kind, name = split_voice_id(value)
    if kind not in ("clone", "piper") or not name:
        return False, "это не пользовательский голос"
    vdir = Path(voices_dir) if voices_dir is not None else VOICES_DIR
    if not vdir.is_dir():
        return False, "папка голосов не найдена"
    try:
        children = list(vdir.iterdir())
    except OSError as exc:
        return False, f"не удалось прочитать папку голосов: {exc}"
    low = name.lower()
    removed = []
    for child in children:
        try:
            if kind == "clone":
                if child.is_dir() and child.name.lower() == low:
                    shutil.rmtree(str(child))
                    removed.append(child.name)
                elif child.is_file() and child.name.lower() == f"{low}.wav":
                    child.unlink()
                    removed.append(child.name)
            else:
                if child.is_file() and child.name.lower() in (f"{low}.onnx", f"{low}.onnx.json"):
                    child.unlink()
                    removed.append(child.name)
        except OSError as exc:
            return False, f"ошибка удаления {child.name}: {exc}"
    if not removed:
        return False, "файлы голоса не найдены"
    return True, ", ".join(sorted(removed))


def _slugify(text):
    out = []
    for ch in str(text).lower():
        if ch in TRANSLIT:
            out.append(TRANSLIT[ch])
        elif ch.isascii() and ch.isalnum():
            out.append(ch)
        else:
            out.append("_")
    slug = re.sub(r"_+", "_", "".join(out)).strip("_")
    return slug


def unique_custom_key(games, title):
    slug = _slugify(title)
    if not slug:
        slug = str(int(time.time()))
    slug = slug[:40].strip("_") or str(int(time.time()))
    key = f"custom:{slug}"
    index = 2
    while key in games:
        key = f"custom:{slug}_{index}"
        index += 1
    return key


def split_args(text):
    text = str(text or "").strip()
    if not text:
        return []
    try:
        tokens = shlex.split(text, posix=False)
    except ValueError:
        tokens = text.split()
    out = []
    for token in tokens:
        if len(token) >= 2 and token[0] == token[-1] and token[0] in "\"'":
            token = token[1:-1]
        if token != "":
            out.append(token)
    return out


def format_args(args):
    parts = []
    for arg in args or []:
        arg = str(arg)
        if arg == "":
            continue
        if any(ch.isspace() for ch in arg):
            parts.append(f'"{arg}"')
        else:
            parts.append(arg)
    return " ".join(parts)


def normalize_query(text):
    return str(text or "").lower().replace("ё", "е").strip()


def alias_key(text):
    if vg is not None:
        try:
            return vg.normalize_text(text)
        except Exception:  # noqa: BLE001
            pass
    return re.sub(r"\s+", " ", normalize_query(text)).strip()


def parse_processes(text):
    items = []
    seen = set()
    for raw in re.split(r"[,;\n]+", str(text or "")):
        name = raw.strip().strip('"')
        if not name:
            continue
        low = name.lower()
        if low in seen:
            continue
        seen.add(low)
        items.append(name)
    return items


def dedupe_aliases(items):
    out = []
    seen = set()
    for item in items or []:
        text = re.sub(r"\s+", " ", str(item)).strip()
        if not text:
            continue
        key = alias_key(text) or text.lower()
        if key in seen:
            continue
        seen.add(key)
        out.append(text)
    return out


def make_card(parent, pad_x=14, pad_y=12):
    outer = tk.Frame(parent, bg=CARD, highlightbackground=BORDER, highlightthickness=1, bd=0)
    inner = tk.Frame(outer, bg=CARD)
    inner.pack(fill="both", expand=True, padx=pad_x, pady=pad_y)
    return outer, inner


class ScrollableFrame(ttk.Frame):
    def __init__(self, parent, bg=CARD, frame_style="Card.TFrame", inner_style="Card.TFrame", padding=(16, 14)):
        super().__init__(parent, style=frame_style)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0, bd=0)
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview, style="Vertical.TScrollbar")
        self.inner = ttk.Frame(self.canvas, style=inner_style, padding=padding)
        self._win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.configure(yscrollcommand=self.vsb.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.vsb.pack(side="right", fill="y")
        self.canvas.scrollable_frame = self
        self.inner.bind("<Configure>", self._on_inner)
        self.canvas.bind("<Configure>", self._on_canvas)

    def _on_inner(self, _event=None):
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def _on_canvas(self, event):
        self.canvas.itemconfigure(self._win, width=event.width)


class VoiceGamesApp:
    def __init__(self, root, silent=False):
        self.root = root
        self.silent = silent
        self.data = {"settings": {}, "games": {}}
        self.proc = None
        self.events = queue.Queue()
        self.after_id = None
        self.closing = False
        self.editing_key = None
        self.aliases = []
        self.wake_words = []
        self.running_flags = {}
        self.status_token = 0
        self.rescan_running = False
        self.tts_checking = False
        self.tts_proc = None
        self.voice_recording = False
        self.record_proc = None
        self.voice_entries = []
        self.voice_meta = {}
        self.voice_label_to_val = {}
        self.voice_val_to_label = {}
        self.voice_missing_value = None
        self._autosave_enabled = not silent
        self._loading_settings = True
        self._settings_autosave_after = None
        self.alias_capturing = False
        self.alias_proc = None
        self.new_game_mode = True
        self.dark_titlebar = False
        self.auto_exe_dir = ""
        self.auto_exe_name = ""
        self.suppress_select = False
        self.category_names = list(DEFAULT_CATEGORY_NAMES)
        self.category_vars = {}
        self.category_checks_frame = None
        self.audio_mic_map = {AUDIO_DEFAULT_LABEL: (None, "")}
        self.audio_out_map = {AUDIO_DEFAULT_LABEL: (None, "")}
        self.engine_label_to_val = {label: val for val, label in TTS_ENGINES}
        self.engine_val_to_label = {val: label for val, label in TTS_ENGINES}
        self.gender_label_to_val = {label: val for val, label in SPEECH_GENDERS}
        self.gender_val_to_label = {val: label for val, label in SPEECH_GENDERS}
        self.launch_label_to_type = {label: typ for typ, label in LAUNCH_TYPES}
        self.launch_type_to_label = {typ: label for typ, label in LAUNCH_TYPES}
        self._configure_root()
        self._setup_styles()
        self._create_vars()
        self._build_ui()
        self._update_listen_ui()
        self._update_restore_button()
        self.after_id = self.root.after(100, self._poll_events)
        self._load_initial_data(show_errors=not silent)
        self.root.after(350, self._maybe_autostart_listening)

    # ------------------------------------------------------------------ окно

    def _configure_root(self):
        self.root.title("Голосовое управление играми")
        self.root.configure(bg=BG)
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        width = min(1180, max(1000, screen_w - 80))
        height = min(860, max(680, screen_h - 90))
        x = max(0, (screen_w - width) // 2)
        y = max(0, (screen_h - height) // 2 - 20)
        self.root.geometry(f"{width}x{height}+{x}+{y}")
        self.root.minsize(1000, 650)
        try:
            icon_path = BASE_DIR / "app_icon.ico"
            if icon_path.is_file():
                self.root.iconbitmap(default=str(icon_path))
        except Exception:  # noqa: BLE001
            pass
        self.root.protocol("WM_DELETE_WINDOW", self.close)
        self.root.option_add("*TCombobox*Listbox.background", INPUT_BG)
        self.root.option_add("*TCombobox*Listbox.foreground", TEXT)
        self.root.option_add("*TCombobox*Listbox.selectBackground", SELECT_BG)
        self.root.option_add("*TCombobox*Listbox.selectForeground", SELECT_FG)
        self.root.option_add("*TCombobox*Listbox.font", "{Segoe UI} 10")
        self.root.bind_all("<MouseWheel>", self._on_mousewheel)
        self.dark_titlebar = apply_dark_titlebar(self.root)

    def _setup_styles(self):
        style = ttk.Style(self.root)
        style.theme_use("clam")

        style.configure(".", background=BG, foreground=TEXT, font=(FONT, 10))
        style.configure("TFrame", background=BG)
        style.configure("Card.TFrame", background=CARD)
        style.configure("TLabel", background=BG, foreground=TEXT, font=(FONT, 10))
        style.configure("Card.TLabel", background=CARD, foreground=TEXT, font=(FONT, 10))
        style.configure("Muted.TLabel", background=CARD, foreground=TEXT_MUTED, font=(FONT, 9))
        style.configure("RootMuted.TLabel", background=BG, foreground=TEXT_MUTED, font=(FONT, 9))
        style.configure("CardTitle.TLabel", background=CARD, foreground=HEADING, font=(FONT, 11, "bold"))
        style.configure("Capture.TLabel", background=CARD, foreground=WARNING, font=(FONT, 9, "bold"))
        style.configure("TSeparator", background=BORDER)

        button_states = [("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)]
        style.configure(
            "TButton", background=BTN_BG, foreground=TEXT, font=(FONT, 9),
            padding=(10, 5), relief="flat", borderwidth=0, focusthickness=0,
            bordercolor=BTN_BG, lightcolor=BTN_BG, darkcolor=BTN_BG,
        )
        style.map(
            "TButton",
            background=button_states,
            foreground=[("disabled", BTN_FG_DISABLED)],
            bordercolor=button_states,
            lightcolor=button_states,
            darkcolor=button_states,
        )
        accent_states = [("disabled", ACCENT_DISABLED), ("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)]
        style.configure(
            "Accent.TButton", background=ACCENT, foreground="#ffffff", font=(FONT, 10, "bold"),
            padding=(14, 7), relief="flat", borderwidth=0, focusthickness=0,
            bordercolor=ACCENT, lightcolor=ACCENT, darkcolor=ACCENT,
        )
        style.map(
            "Accent.TButton",
            background=accent_states,
            foreground=[("disabled", "#8091b3")],
            bordercolor=accent_states,
            lightcolor=accent_states,
            darkcolor=accent_states,
        )
        danger_states = [("disabled", DANGER_DISABLED), ("pressed", DANGER_PRESSED), ("active", DANGER_HOVER)]
        style.configure(
            "Danger.TButton", background=DANGER, foreground="#ffffff", font=(FONT, 10, "bold"),
            padding=(14, 7), relief="flat", borderwidth=0, focusthickness=0,
            bordercolor=DANGER, lightcolor=DANGER, darkcolor=DANGER,
        )
        style.map(
            "Danger.TButton",
            background=danger_states,
            foreground=[("disabled", "#a88a8c")],
            bordercolor=danger_states,
            lightcolor=danger_states,
            darkcolor=danger_states,
        )

        style.configure(
            "TNotebook", background=BG, borderwidth=0, tabmargins=(0, 0, 0, 0),
            bordercolor=BG, lightcolor=BG, darkcolor=BG,
        )
        style.configure(
            "TNotebook.Tab", background=TAB_IDLE, foreground=TEXT_MUTED, padding=(18, 9),
            font=(FONT, 10), borderwidth=0, relief="flat",
            bordercolor=BG, lightcolor=TAB_IDLE, darkcolor=TAB_IDLE,
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", TAB_SELECTED), ("active", TAB_ACTIVE)],
            foreground=[("selected", ACCENT_TEXT), ("active", TEXT)],
            lightcolor=[("selected", TAB_SELECTED), ("active", TAB_ACTIVE)],
            darkcolor=[("selected", TAB_SELECTED), ("active", TAB_ACTIVE)],
            font=[("selected", (FONT, 10, "bold"))],
            padding=[("selected", (18, 9))],
        )

        style.configure(
            "Treeview", background=TREE_BG, fieldbackground=TREE_BG, foreground=TEXT, rowheight=29,
            font=(FONT, 10), borderwidth=0, relief="flat", bordercolor=TREE_BG,
            lightcolor=TREE_BG, darkcolor=TREE_BG,
        )
        style.map(
            "Treeview",
            background=[("selected", SELECT_BG)],
            foreground=[("selected", SELECT_FG)],
        )
        style.configure(
            "Treeview.Heading", background=TREE_HEAD_BG, foreground=TREE_HEAD_FG, font=(FONT, 9, "bold"),
            padding=(8, 7), relief="flat", borderwidth=0,
            bordercolor=TREE_HEAD_BG, lightcolor=TREE_HEAD_BG, darkcolor=TREE_HEAD_BG,
        )
        style.map(
            "Treeview.Heading",
            background=[("active", "#232a36")],
            foreground=[("active", HEADING)],
        )

        style.configure(
            "TEntry", fieldbackground=INPUT_BG, foreground=TEXT, insertcolor=HEADING,
            selectbackground=SELECT_BG, selectforeground=SELECT_FG,
            padding=(7, 5), bordercolor=BORDER, lightcolor=INPUT_BG, darkcolor=INPUT_BG,
        )
        style.map(
            "TEntry",
            bordercolor=[("focus", ACCENT), ("disabled", BORDER)],
            lightcolor=[("focus", INPUT_BG)],
            darkcolor=[("focus", INPUT_BG)],
            fieldbackground=[("disabled", CARD)],
            foreground=[("disabled", TEXT_FAINT)],
        )
        style.configure(
            "TCombobox", fieldbackground=INPUT_BG, background="#1c2129", foreground=TEXT,
            insertcolor=HEADING, selectbackground=SELECT_BG, selectforeground=SELECT_FG,
            padding=(7, 5), arrowcolor="#9aa6b8", arrowsize=14, troughcolor=INPUT_BG,
            bordercolor=BORDER, lightcolor=INPUT_BG, darkcolor=INPUT_BG,
        )
        style.map(
            "TCombobox",
            fieldbackground=[("readonly", INPUT_BG), ("disabled", CARD)],
            foreground=[("readonly", TEXT), ("disabled", TEXT_FAINT)],
            background=[("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)],
            bordercolor=[("focus", ACCENT)],
            lightcolor=[("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)],
            darkcolor=[("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)],
            arrowcolor=[("disabled", TEXT_FAINT), ("active", HEADING)],
        )
        style.configure(
            "TSpinbox", fieldbackground=INPUT_BG, foreground=TEXT, insertcolor=HEADING,
            selectbackground=SELECT_BG, selectforeground=SELECT_FG,
            padding=(7, 5), background="#1c2129", arrowcolor="#9aa6b8", arrowsize=12,
            troughcolor=INPUT_BG, bordercolor=BORDER, lightcolor=INPUT_BG, darkcolor=INPUT_BG,
        )
        style.map(
            "TSpinbox",
            bordercolor=[("focus", ACCENT)],
            lightcolor=[("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)],
            darkcolor=[("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)],
            background=[("disabled", BTN_DISABLED), ("pressed", BTN_PRESSED), ("active", HOVER)],
            arrowcolor=[("disabled", TEXT_FAINT), ("active", HEADING)],
        )

        check_bg = [("disabled", BTN_DISABLED), ("selected", ACCENT), ("!selected", FIELD)]
        check_fg = [("disabled", TEXT_FAINT), ("selected", "#ffffff"), ("!selected", ACCENT)]
        check_border = [("disabled", BORDER), ("selected", ACCENT), ("!selected", "#3a4350")]
        style.configure(
            "TCheckbutton", background=BG, foreground=TEXT, font=(FONT, 10), focusthickness=0,
            indicatorbackground=FIELD, indicatorforeground=ACCENT,
            upperbordercolor="#3a4350", lowerbordercolor="#3a4350",
        )
        style.map(
            "TCheckbutton",
            background=[("active", BG)],
            foreground=[("disabled", TEXT_FAINT)],
            indicatorbackground=check_bg,
            indicatorforeground=check_fg,
            upperbordercolor=check_border,
            lowerbordercolor=check_border,
        )
        style.configure(
            "Card.TCheckbutton", background=CARD, foreground=TEXT, font=(FONT, 10), focusthickness=0,
            indicatorbackground=FIELD, indicatorforeground=ACCENT,
            upperbordercolor="#3a4350", lowerbordercolor="#3a4350",
        )
        style.map(
            "Card.TCheckbutton",
            background=[("active", CARD)],
            foreground=[("disabled", TEXT_FAINT)],
            indicatorbackground=check_bg,
            indicatorforeground=check_fg,
            upperbordercolor=check_border,
            lowerbordercolor=check_border,
        )
        style.configure(
            "TRadiobutton", background=BG, foreground=TEXT, font=(FONT, 10), focusthickness=0,
            indicatorbackground=FIELD, indicatorforeground=ACCENT,
            upperbordercolor="#3a4350", lowerbordercolor="#3a4350",
        )
        style.map(
            "TRadiobutton",
            background=[("active", BG)],
            foreground=[("disabled", TEXT_FAINT)],
            indicatorbackground=check_bg,
            indicatorforeground=check_fg,
            upperbordercolor=check_border,
            lowerbordercolor=check_border,
        )

        style.configure(
            "TLabelframe", background=BG, bordercolor=BORDER, lightcolor=BG, darkcolor=BG,
        )
        style.configure(
            "TLabelframe.Label", background=BG, foreground=ACCENT_TEXT, font=(FONT, 10, "bold"),
        )
        style.configure(
            "Card.TLabelframe", background=CARD, bordercolor=BORDER, lightcolor=CARD,
            darkcolor=CARD, relief="solid", borderwidth=1,
        )
        style.configure(
            "Card.TLabelframe.Label", background=CARD, foreground=ACCENT_TEXT, font=(FONT, 10, "bold"),
        )

        scroll_states = [("pressed", SCROLL_PRESSED), ("active", SCROLL_HOVER)]
        for scroll_style in ("TScrollbar", "Vertical.TScrollbar", "Horizontal.TScrollbar"):
            style.configure(
                scroll_style, background=SCROLL_BG, troughcolor=CARD, bordercolor=CARD,
                lightcolor=SCROLL_BG, darkcolor=SCROLL_BG, arrowcolor=TEXT_MUTED, arrowsize=12,
                relief="flat", borderwidth=0, gripcount=0,
            )
            style.map(
                scroll_style,
                background=scroll_states,
                lightcolor=scroll_states,
                darkcolor=scroll_states,
            )
        dark_scroll_states = [("pressed", "#35455a"), ("active", "#283340")]
        style.configure(
            "Dark.Vertical.TScrollbar", background="#1b232e", troughcolor=LOG_BG, bordercolor=LOG_BG,
            lightcolor="#1b232e", darkcolor="#1b232e", arrowcolor="#7d8a9d", arrowsize=11,
            relief="flat", borderwidth=0, gripcount=0,
        )
        style.map(
            "Dark.Vertical.TScrollbar",
            background=dark_scroll_states,
            lightcolor=dark_scroll_states,
            darkcolor=dark_scroll_states,
        )

        style.configure(
            "TProgressbar", background=ACCENT, troughcolor=FIELD, bordercolor=BORDER,
            lightcolor=ACCENT, darkcolor=ACCENT,
        )
        style.configure(
            "Horizontal.TProgressbar", background=ACCENT, troughcolor=FIELD, bordercolor=BORDER,
            lightcolor=ACCENT, darkcolor=ACCENT, thickness=12,
        )
        style.configure(
            "Volume.Horizontal.TScale", background=ACCENT, troughcolor=FIELD, bordercolor=BORDER,
            lightcolor=ACCENT, darkcolor=ACCENT, borderwidth=0, sliderlength=18,
            sliderthickness=18, gripcount=0, troughrelief="flat", sliderrelief="flat",
        )
        style.map(
            "Volume.Horizontal.TScale",
            background=[("disabled", BORDER), ("pressed", "#6a93ff"), ("active", "#6a93ff"),
                        ("!disabled", ACCENT)],
            troughcolor=[("disabled", INPUT_BG), ("!disabled", FIELD)],
            lightcolor=[("disabled", BORDER), ("!disabled", ACCENT)],
            darkcolor=[("disabled", BORDER), ("!disabled", ACCENT)],
        )

    def _create_vars(self):
        self.search_var = tk.StringVar()
        self.title_var = tk.StringVar()
        self.launch_type_var = tk.StringVar(value=LAUNCH_TYPES[0][1])
        self.exe_path_var = tk.StringVar()
        self.args_var = tk.StringVar()
        self.workdir_var = tk.StringVar()
        self.steam_id_var = tk.StringVar()
        self.url_var = tk.StringVar()
        self.install_dir_var = tk.StringVar()
        self.processes_var = tk.StringVar()
        self.alias_entry_var = tk.StringVar()
        self.new_category_var = tk.StringVar()
        self.wake_entry_var = tk.StringVar()
        self.var_standby_mode = tk.BooleanVar(value=True)
        self.var_standby_wake = tk.BooleanVar(value=False)
        self.var_require_wake = tk.BooleanVar(value=False)
        self.var_awake_sec = tk.StringVar(value="30")
        self.var_wake_ack = tk.StringVar(value="Слушаю")
        self.var_auto_listen = tk.BooleanVar(value=True)
        self.var_voice_reply = tk.BooleanVar(value=True)
        self.var_tts_engine = tk.StringVar(value=TTS_ENGINES[0][1])
        self.var_tts_voice = tk.StringVar(value=TTS_VOICES[0][1])
        self.var_tts_rate = tk.StringVar(value="1")
        self.var_tts_volume = tk.DoubleVar(value=100.0)
        self.var_speech_gender = tk.StringVar(value=SPEECH_GENDERS[0][1])
        self.var_use_gigaam = tk.BooleanVar(value=True)
        self.var_use_llm = tk.BooleanVar(value=True)
        self.var_close_timeout = tk.StringVar(value="5")
        self.var_mic_device = tk.StringVar(value=AUDIO_DEFAULT_LABEL)
        self.var_output_device = tk.StringVar(value=AUDIO_DEFAULT_LABEL)
        for var in (
            self.var_tts_engine, self.var_tts_voice, self.var_speech_gender,
            self.var_tts_rate, self.var_tts_volume, self.var_voice_reply,
        ):
            var.trace_add("write", self._on_setting_changed)

    # ---------------------------------------------------------------- сборка

    def _build_ui(self):
        self._build_top_bar()
        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(side="top", fill="both", expand=True, padx=12, pady=(10, 8))
        self._build_games_tab()
        self._build_activities_tab()
        self._build_settings_tab()
        self._build_log_tab()

    def _build_top_bar(self):
        top = tk.Frame(self.root, bg=CARD)
        top.pack(side="top", fill="x")
        top.grid_columnconfigure(0, weight=1)
        left = tk.Frame(top, bg=CARD)
        left.grid(row=0, column=0, sticky="w", padx=(18, 0), pady=(12, 10))
        tk.Label(
            left, text="Голосовое управление играми", bg=CARD, fg=HEADING, font=(FONT, 16, "bold"),
        ).pack(anchor="w")
        self.status_label = tk.Label(
            left, text="Готово", bg=CARD, fg=TEXT_MUTED, font=(FONT, 9), anchor="w",
        )
        self.status_label.pack(anchor="w", pady=(2, 0))

        right = tk.Frame(top, bg=CARD)
        right.grid(row=0, column=1, sticky="e", padx=(0, 18), pady=(12, 10))
        self.listen_btn = ttk.Button(
            right, text="▶ Запустить прослушивание", style="Accent.TButton", command=self._toggle_listening,
        )
        self.listen_btn.pack(side="left")
        self.indicator_label = tk.Label(
            right, text="● Остановлено", bg=CARD, fg=TEXT_FAINT, font=(FONT, 10, "bold"),
        )
        self.indicator_label.pack(side="left", padx=(16, 0))

        tk.Frame(self.root, bg=BORDER, height=1).pack(side="top", fill="x")

    def _build_log_tab(self):
        tab = ttk.Frame(self.notebook, style="TFrame", padding=(12, 10, 12, 10))
        self.notebook.add(tab, text="Журнал прослушивания")
        self.log_tab = tab
        panel = tk.Frame(tab, bg=LOG_BG, highlightbackground=BORDER, highlightthickness=1)
        panel.pack(fill="both", expand=True)
        body = tk.Frame(panel, bg=LOG_BG)
        body.pack(fill="both", expand=True)
        self.log_text = tk.Text(
            body, height=24, bg=LOG_BG, fg=LOG_FG, insertbackground=LOG_FG, font=(MONO, 9),
            relief="flat", bd=0, wrap="word", state="disabled", padx=10, pady=6,
            selectbackground=SELECT_BG, selectforeground=SELECT_FG,
            inactiveselectbackground="#243454", highlightthickness=0,
        )
        self.log_scroll = ttk.Scrollbar(
            body, orient="vertical", command=self.log_text.yview, style="Dark.Vertical.TScrollbar",
        )
        self.log_text.configure(yscrollcommand=self.log_scroll.set)
        self.log_text.pack(side="left", fill="both", expand=True)
        self.log_scroll.pack(side="right", fill="y")
        self.log_text.tag_configure("dim", foreground=LOG_DIM)
        self.log_text.configure(state="normal")
        self.log_text.insert("end", "Журнал появится здесь после запуска прослушивания.\n", ("dim",))
        self.log_text.configure(state="disabled")

    def _build_games_tab(self):
        tab = ttk.Frame(self.notebook, style="TFrame", padding=(12, 10, 12, 0))
        self.notebook.add(tab, text="Игры и команды")
        tab.rowconfigure(0, weight=1)
        tab.columnconfigure(0, weight=0, minsize=500)
        tab.columnconfigure(1, weight=1, minsize=400)

        left_card, left = make_card(tab)
        left_card.grid(row=0, column=0, sticky="nsew", padx=(0, 10), pady=(0, 10))

        search_row = tk.Frame(left, bg=CARD)
        search_row.pack(side="top", fill="x", pady=(0, 8))
        ttk.Label(search_row, text="Поиск:", style="Card.TLabel").pack(side="left")
        self.search_entry = ttk.Entry(search_row, textvariable=self.search_var)
        self.search_entry.pack(side="left", fill="x", expand=True, padx=(8, 0))
        self.search_var.trace_add("write", lambda *_: self.refresh_tree(keep_new=True))
        self.search_entry.bind("<Escape>", lambda _e: self.search_var.set(""))

        btns = tk.Frame(left, bg=CARD)
        btns.pack(side="bottom", fill="x", pady=(10, 0))
        btns.columnconfigure(0, weight=1)
        btns.columnconfigure(1, weight=1)
        self.btn_autocheck = ttk.Button(
            btns, text="Автопроверка игр", style="Accent.TButton", command=self._autocheck_games,
        )
        self.btn_autocheck.grid(row=0, column=0, columnspan=2, sticky="ew")
        self.btn_add = ttk.Button(btns, text="Добавить игру", command=self._new_game)
        self.btn_add.grid(row=1, column=0, sticky="ew", padx=(0, 4), pady=(8, 0))
        self.btn_refresh = ttk.Button(btns, text="Обновить список", command=self._rescan)
        self.btn_refresh.grid(row=1, column=1, sticky="ew", padx=(4, 0), pady=(8, 0))
        self.btn_restore = ttk.Button(btns, text="Вернуть скрытые (0)", command=self._restore_hidden)
        self.btn_restore.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(8, 0))

        tree_box = ttk.Frame(left, style="Card.TFrame")
        tree_box.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(
            tree_box, columns=("title", "aliases", "status", "source"), show="headings",
            selectmode="browse", height=16,
        )
        self.tree.heading("title", text="Название", anchor="w")
        self.tree.heading("aliases", text="Команд", anchor="center")
        self.tree.heading("status", text="Статус", anchor="center")
        self.tree.heading("source", text="Источник", anchor="center")
        self.tree.column("title", width=206, minwidth=120, stretch=True, anchor="w")
        self.tree.column("aliases", width=64, minwidth=56, stretch=False, anchor="center")
        self.tree.column("status", width=108, minwidth=96, stretch=False, anchor="center")
        self.tree.column("source", width=86, minwidth=76, stretch=False, anchor="center")
        self.tree.tag_configure("running", foreground=SUCCESS)
        self.tree.tag_configure("installed", foreground=TEXT)
        self.tree.tag_configure("notinstalled", foreground=TEXT_FAINT)
        tree_sb = ttk.Scrollbar(tree_box, orient="vertical", command=self.tree.yview, style="Vertical.TScrollbar")
        self.tree.configure(yscrollcommand=tree_sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        tree_sb.pack(side="right", fill="y")
        self.tree.bind("<<TreeviewSelect>>", self._on_tree_select)

        right_card = tk.Frame(tab, bg=CARD, highlightbackground=BORDER, highlightthickness=1, bd=0)
        right_card.grid(row=0, column=1, sticky="nsew", pady=(0, 10))
        footer = tk.Frame(right_card, bg=CARD)
        footer.pack(side="bottom", fill="x")
        tk.Frame(footer, bg=BORDER, height=1).pack(side="top", fill="x")
        actions = tk.Frame(footer, bg=CARD)
        actions.pack(fill="x", padx=16, pady=10)
        self.btn_save_game = ttk.Button(actions, text="Сохранить изменения", style="Accent.TButton", command=self._save_game)
        self.btn_save_game.pack(side="left")
        self.btn_reset_game = ttk.Button(actions, text="Сбросить", command=self._reset_editor)
        self.btn_reset_game.pack(side="left", padx=(8, 0))
        self.btn_delete_game = ttk.Button(actions, text="Удалить игру", style="Danger.TButton", command=self._delete_game)
        self.btn_delete_game.pack(side="right")
        self.editor_scroll = ScrollableFrame(
            right_card, bg=CARD, frame_style="Card.TFrame", inner_style="Card.TFrame", padding=(16, 14),
        )
        self.editor_scroll.pack(fill="both", expand=True)
        self._build_editor(self.editor_scroll.inner)

    def _build_editor(self, parent):
        head = ttk.Frame(parent, style="Card.TFrame")
        head.pack(fill="x", pady=(0, 10))
        ttk.Label(head, text="Редактор игры", style="CardTitle.TLabel").pack(side="left")
        self.key_label = ttk.Label(head, text="", style="Muted.TLabel")
        self.key_label.pack(side="right")

        form = ttk.Frame(parent, style="Card.TFrame")
        form.pack(fill="x")
        form.columnconfigure(1, weight=1)

        ttk.Label(form, text="Название", style="Card.TLabel").grid(row=0, column=0, sticky="w", padx=(0, 12), pady=5)
        self.title_entry = ttk.Entry(form, textvariable=self.title_var)
        self.title_entry.grid(row=0, column=1, sticky="ew", pady=5)

        ttk.Label(form, text="Способ запуска", style="Card.TLabel").grid(row=1, column=0, sticky="w", padx=(0, 12), pady=5)
        self.launch_combo = ttk.Combobox(
            form, textvariable=self.launch_type_var, values=[label for _t, label in LAUNCH_TYPES],
            state="readonly", width=30,
        )
        self.launch_combo.grid(row=1, column=1, sticky="w", pady=5)
        self.launch_combo.bind("<<ComboboxSelected>>", self._on_launch_type_change)

        self.type_container = ttk.Frame(form, style="Card.TFrame")
        self.type_container.grid(row=2, column=0, columnspan=2, sticky="ew")

        self.type_frames = {}
        exe = ttk.Frame(self.type_container, style="Card.TFrame")
        exe.columnconfigure(1, weight=1)
        ttk.Label(exe, text="Путь к файлу", style="Card.TLabel").grid(row=0, column=0, sticky="w", padx=(0, 12), pady=5)
        exe_row = ttk.Frame(exe, style="Card.TFrame")
        exe_row.grid(row=0, column=1, sticky="ew", pady=5)
        exe_row.columnconfigure(0, weight=1)
        self.exe_entry = ttk.Entry(exe_row, textvariable=self.exe_path_var)
        self.exe_entry.grid(row=0, column=0, sticky="ew")
        ttk.Button(exe_row, text="Обзор…", command=self._browse_exe).grid(row=0, column=1, padx=(6, 0))
        ttk.Label(exe, text="Аргументы запуска", style="Card.TLabel").grid(row=1, column=0, sticky="w", padx=(0, 12), pady=5)
        self.args_entry = ttk.Entry(exe, textvariable=self.args_var)
        self.args_entry.grid(row=1, column=1, sticky="ew", pady=5)
        ttk.Label(exe, text="Рабочая папка", style="Card.TLabel").grid(row=2, column=0, sticky="w", padx=(0, 12), pady=5)
        self.workdir_entry = ttk.Entry(exe, textvariable=self.workdir_var)
        self.workdir_entry.grid(row=2, column=1, sticky="ew", pady=5)
        self.type_frames["exe"] = exe

        steam = ttk.Frame(self.type_container, style="Card.TFrame")
        steam.columnconfigure(1, weight=1)
        ttk.Label(steam, text="Steam ID", style="Card.TLabel").grid(row=0, column=0, sticky="w", padx=(0, 12), pady=5)
        self.steam_entry = ttk.Entry(steam, textvariable=self.steam_id_var, width=18)
        self.steam_entry.grid(row=0, column=1, sticky="w", pady=5)
        self.type_frames["steam"] = steam

        url = ttk.Frame(self.type_container, style="Card.TFrame")
        url.columnconfigure(1, weight=1)
        ttk.Label(url, text="Ссылка / протокол", style="Card.TLabel").grid(row=0, column=0, sticky="w", padx=(0, 12), pady=5)
        self.url_entry = ttk.Entry(url, textvariable=self.url_var)
        self.url_entry.grid(row=0, column=1, sticky="ew", pady=5)
        self.type_frames["url"] = url
        self.type_frames["exe"].pack(fill="x")

        ttk.Label(form, text="Папка игры", style="Card.TLabel").grid(row=3, column=0, sticky="w", padx=(0, 12), pady=5)
        dir_row = ttk.Frame(form, style="Card.TFrame")
        dir_row.grid(row=3, column=1, sticky="ew", pady=5)
        dir_row.columnconfigure(0, weight=1)
        self.install_entry = ttk.Entry(dir_row, textvariable=self.install_dir_var)
        self.install_entry.grid(row=0, column=0, sticky="ew")
        ttk.Button(dir_row, text="Обзор…", command=self._browse_install_dir).grid(row=0, column=1, padx=(6, 0))

        ttk.Label(form, text="Процессы для закрытия", style="Card.TLabel").grid(row=4, column=0, sticky="w", padx=(0, 12), pady=5)
        self.processes_entry = ttk.Entry(form, textvariable=self.processes_var)
        self.processes_entry.grid(row=4, column=1, sticky="ew", pady=5)
        ttk.Label(
            form, text="Имена .exe через запятую, например: game.exe, launcher.exe",
            style="Muted.TLabel",
        ).grid(row=5, column=1, sticky="w", pady=(0, 2))

        cat_lf = ttk.Labelframe(parent, text=" Категории ", style="Card.TLabelframe", padding=(10, 8))
        cat_lf.pack(fill="x", pady=(12, 0))
        self.category_checks_frame = ttk.Frame(cat_lf, style="Card.TFrame")
        self.category_checks_frame.pack(fill="x")
        cat_add_row = ttk.Frame(cat_lf, style="Card.TFrame")
        cat_add_row.pack(fill="x", pady=(8, 0))
        self.new_category_entry = ttk.Entry(cat_add_row, textvariable=self.new_category_var)
        self.new_category_entry.pack(side="left", fill="x", expand=True)
        self.new_category_entry.bind("<Return>", lambda _e: self._add_custom_category())
        ttk.Button(cat_add_row, text="Добавить категорию", command=self._add_custom_category).pack(
            side="left", padx=(6, 0)
        )
        ttk.Label(
            cat_lf,
            text="Отметьте одну или несколько категорий — по ним программа подбирает игры по настроению. "
                 "Можно вписать свою категорию.",
            style="Muted.TLabel", wraplength=420, justify="left",
        ).pack(anchor="w", pady=(8, 0))
        self._render_category_checks()

        lf = ttk.Labelframe(parent, text=" Голосовые команды ", style="Card.TLabelframe", padding=(10, 8))
        lf.pack(fill="x", pady=(12, 0))
        lb_box = ttk.Frame(lf, style="Card.TFrame")
        lb_box.pack(fill="x")
        self.alias_listbox = tk.Listbox(
            lb_box, height=4, bg=FIELD, fg=TEXT, selectbackground=SELECT_BG, selectforeground=SELECT_FG,
            highlightthickness=1, highlightbackground=BORDER, highlightcolor=ACCENT, relief="flat",
            bd=0, selectborderwidth=0, font=(FONT, 10), activestyle="none", exportselection=False,
        )
        alias_sb = ttk.Scrollbar(lb_box, orient="vertical", command=self.alias_listbox.yview, style="Vertical.TScrollbar")
        self.alias_listbox.configure(yscrollcommand=alias_sb.set)
        self.alias_listbox.pack(side="left", fill="both", expand=True)
        alias_sb.pack(side="right", fill="y")
        self.alias_listbox.bind("<Delete>", lambda _e: self._remove_alias())

        add_row = ttk.Frame(lf, style="Card.TFrame")
        add_row.pack(fill="x", pady=(8, 0))
        self.alias_entry = ttk.Entry(add_row, textvariable=self.alias_entry_var)
        self.alias_entry.pack(side="left", fill="x", expand=True)
        self.alias_entry.bind("<Return>", self._on_alias_enter)
        ttk.Button(add_row, text="Добавить", command=self._add_alias).pack(side="left", padx=(6, 0))
        ttk.Button(add_row, text="Удалить", command=self._remove_alias).pack(side="left", padx=(6, 0))

        voice_row = ttk.Frame(lf, style="Card.TFrame")
        voice_row.pack(fill="x", pady=(8, 0))
        self.btn_voice_alias = ttk.Button(
            voice_row, text=ALIAS_BUTTON_TEXT, command=self._on_voice_alias_click,
        )
        self.btn_voice_alias.pack(side="left")
        self.alias_hint_label = ttk.Label(voice_row, text="", style="Muted.TLabel")
        self.alias_hint_label.pack(side="left", padx=(10, 0))

        ttk.Label(
            lf,
            text="Слова, которыми вы называете игру: например, дедлок, до блок, контра. "
                 "Глаголы «запусти», «закрой», «выключи» добавляются автоматически",
            style="Muted.TLabel", wraplength=420, justify="left",
        ).pack(anchor="w", pady=(8, 0))

    # ------------------------------------------------------------- активности

    def _activity_default_map(self):
        if vg is not None:
            try:
                return vg.default_activities()
            except Exception:  # noqa: BLE001
                pass
        return {}

    def _activities_map(self):
        if not isinstance(self.data.get("activities"), dict):
            self.data["activities"] = self._activity_default_map()
        if not isinstance(self.data.get("activities"), dict):
            self.data["activities"] = {}
        return self.data["activities"]

    def _custom_apps_map(self):
        if not isinstance(self.data.get("apps"), dict):
            self.data["apps"] = {}
        return self.data["apps"]

    def _gui_app_catalog(self):
        custom = self._custom_apps_map()
        if vg is not None:
            try:
                return vg.build_app_catalog(custom)
            except Exception:  # noqa: BLE001
                pass
        return {}

    def _set_act_hint(self, text):
        try:
            self.act_hint_label.configure(text=text)
        except Exception:  # noqa: BLE001
            pass

    def _build_activities_tab(self):
        tab = ttk.Frame(self.notebook, style="TFrame")
        self.notebook.add(tab, text="Активности")
        self.activities_tab = tab
        outer = ScrollableFrame(
            tab, bg=BG, frame_style="TFrame", inner_style="TFrame", padding=(10, 10, 10, 4),
        )
        outer.pack(fill="both", expand=True)
        inner = outer.inner
        inner.columnconfigure(0, weight=0, minsize=380)
        inner.columnconfigure(1, weight=1, minsize=440)

        left_card, left = make_card(inner, pad_x=14, pad_y=12)
        left_card.grid(row=0, column=0, sticky="ns", padx=(0, 8), pady=(0, 6))
        ttk.Label(left, text="Виды деятельности", style="CardTitle.TLabel").pack(anchor="w", pady=(0, 4))
        ttk.Label(
            left,
            text="Скажите «давай работать», «давай рисовать», «давай писать» — программа закроет игры, "
                 "откроет выбранные приложения и включит музыку. Чтобы завершить, скажем «заверши работу».",
            style="Muted.TLabel", wraplength=330, justify="left",
        ).pack(anchor="w", pady=(0, 8))
        box = ttk.Frame(left, style="Card.TFrame")
        box.pack(fill="x", expand=False)
        self.activity_tree = ttk.Treeview(
            box, columns=("title", "aliases", "apps"), show="headings",
            selectmode="browse", height=8,
        )
        self.activity_tree.heading("title", text="Название", anchor="w")
        self.activity_tree.heading("aliases", text="Фразы", anchor="w")
        self.activity_tree.heading("apps", text="Программ", anchor="center")
        self.activity_tree.column("title", width=110, anchor="w", stretch=False)
        self.activity_tree.column("aliases", width=150, anchor="w")
        self.activity_tree.column("apps", width=62, anchor="center", stretch=False)
        tree_sb = ttk.Scrollbar(box, orient="vertical", command=self.activity_tree.yview, style="Vertical.TScrollbar")
        self.activity_tree.configure(yscrollcommand=tree_sb.set)
        self.activity_tree.pack(side="left", fill="both", expand=True)
        tree_sb.pack(side="right", fill="y")
        self.activity_tree.bind("<<TreeviewSelect>>", self._on_activity_select)
        btns = tk.Frame(left, bg=CARD)
        btns.pack(fill="x", pady=(10, 0))
        btns.columnconfigure(0, weight=1)
        btns.columnconfigure(1, weight=1)
        ttk.Button(btns, text="Новая", command=self._new_activity, style="Accent.TButton").grid(
            row=0, column=0, sticky="ew", padx=(0, 4),
        )
        ttk.Button(btns, text="Удалить", command=self._delete_activity).grid(
            row=0, column=1, sticky="ew", padx=(4, 0),
        )

        right_card, right = make_card(inner, pad_x=14, pad_y=12)
        right_card.grid(row=0, column=1, sticky="nsew", pady=(0, 6))
        ttk.Label(right, text="Настройка вида деятельности", style="CardTitle.TLabel").pack(anchor="w", pady=(0, 8))

        self.var_act_title = tk.StringVar()
        self.var_act_aliases = tk.StringVar()
        self.var_act_close_games = tk.BooleanVar(value=True)
        self.var_act_play_music = tk.BooleanVar(value=False)
        self.act_app_vars = {}
        self.editing_activity = None
        self._act_tree_guard = False

        form = ttk.Frame(right, style="Card.TFrame")
        form.pack(fill="x")
        form.columnconfigure(1, weight=1)
        ttk.Label(form, text="Название", style="Card.TLabel").grid(row=0, column=0, sticky="w", pady=4)
        self.act_title_entry = ttk.Entry(form, textvariable=self.var_act_title)
        self.act_title_entry.grid(row=0, column=1, sticky="ew", padx=(10, 0), pady=4)
        ttk.Label(form, text="Фразы для голоса", style="Card.TLabel").grid(row=1, column=0, sticky="w", pady=4)
        self.act_aliases_entry = ttk.Entry(form, textvariable=self.var_act_aliases)
        self.act_aliases_entry.grid(row=1, column=1, sticky="ew", padx=(10, 0), pady=4)
        ttk.Label(
            right,
            text="Через запятую — любая команда-фраза: «работа», «за работу», «поработать».",
            style="Muted.TLabel", wraplength=440, justify="left",
        ).pack(anchor="w", pady=(0, 8))

        ttk.Label(right, text="Программы", style="CardTitle.TLabel").pack(anchor="w", pady=(6, 6))
        apps_box = tk.Frame(right, bg=CARD)
        apps_box.pack(fill="x")
        self.act_apps_canvas = tk.Canvas(
            apps_box, bg=CARD, highlightthickness=0, bd=0, height=190, borderwidth=0,
        )
        apps_scrollbar = ttk.Scrollbar(apps_box, orient="vertical", command=self.act_apps_canvas.yview, style="Vertical.TScrollbar")
        self.act_apps_canvas.configure(yscrollcommand=apps_scrollbar.set)
        self.act_apps_inner = tk.Frame(self.act_apps_canvas, bg=CARD)
        self.act_apps_win = self.act_apps_canvas.create_window((0, 0), window=self.act_apps_inner, anchor="nw")
        self.act_apps_canvas.bind("<Configure>", self._on_act_apps_canvas_resize)
        self.act_apps_inner.bind("<Configure>", self._on_act_apps_inner_configure)
        self.act_apps_canvas.pack(side="left", fill="x", expand=True)
        apps_scrollbar.pack(side="right", fill="y")

        custom_add_row = ttk.Frame(right, style="Card.TFrame")
        custom_add_row.pack(fill="x", pady=(8, 0))
        self.btn_add_custom_program = ttk.Button(
            custom_add_row, text="+ Добавить свою программу…", command=self._open_add_program_dialog,
        )
        self.btn_add_custom_program.pack(side="left")
        ttk.Label(
            custom_add_row, text="любой .exe или ярлык — появится в списке выше с пометкой «(своя)»",
            style="Muted.TLabel",
        ).pack(side="left", padx=(8, 0))

        self.var_act_close_games.set(True)
        ttk.Checkbutton(
            right, text="Закрывать запущенные игры", variable=self.var_act_close_games, style="Card.TCheckbutton",
        ).pack(anchor="w", pady=(12, 2))
        ttk.Checkbutton(
            right, text="Включать музыку в фоне", variable=self.var_act_play_music, style="Card.TCheckbutton",
        ).pack(anchor="w", pady=(2, 8))
        self.btn_save_activity = ttk.Button(
            right, text="Сохранить деятельность", style="Accent.TButton", command=self._save_activity,
        )
        self.btn_save_activity.pack(anchor="w", pady=(4, 0))
        self.act_hint_label = ttk.Label(right, text="", style="Muted.TLabel", wraplength=440, justify="left")
        self.act_hint_label.pack(anchor="w", pady=(8, 0))

    def _on_act_apps_canvas_resize(self, event):
        try:
            self.act_apps_canvas.itemconfigure(self.act_apps_win, width=event.width)
        except Exception:  # noqa: BLE001
            pass

    def _on_act_apps_inner_configure(self, _event=None):
        try:
            self.act_apps_canvas.configure(scrollregion=self.act_apps_canvas.bbox("all"))
        except Exception:  # noqa: BLE001
            pass

    def _refresh_activities_tree(self, select_id=None):
        self._act_tree_guard = True
        try:
            self.activity_tree.delete(*self.activity_tree.get_children())
            acts = self._activities_map()
            target = (
                select_id if select_id in acts
                else (self.editing_activity if self.editing_activity in acts else next(iter(acts), None))
            )
            for aid, act in acts.items():
                aliases = ", ".join(act.get("aliases") or [])
                if len(aliases) > 64:
                    aliases = aliases[:61] + "…"
                self.activity_tree.insert(
                    "", "end", iid=aid,
                    values=(act.get("title") or aid, aliases, len(act.get("apps") or [])),
                )
            if target and self.activity_tree.exists(target):
                self.activity_tree.selection_set(target)
                self.activity_tree.focus(target)
        finally:
            self._act_tree_guard = False
        if target:
            self._load_activity_into_form(target)
        else:
            self._blank_activity_form()

    def _load_activity_into_form(self, aid):
        acts = self._activities_map()
        act = acts.get(aid)
        if not isinstance(act, dict):
            return
        self.editing_activity = aid
        self.var_act_title.set(act.get("title") or aid)
        self.var_act_aliases.set(", ".join(act.get("aliases") or []))
        self.var_act_close_games.set(bool(act.get("close_games")))
        self.var_act_play_music.set(bool(act.get("play_music")))
        self._rebuild_activity_app_checks(selected=act.get("apps") or [])
        self._set_act_hint("")

    def _blank_activity_form(self):
        self.editing_activity = None
        self.var_act_title.set("")
        self.var_act_aliases.set("")
        self.var_act_close_games.set(False)
        self.var_act_play_music.set(False)
        for _app_id, var in list(self.act_app_vars.items()):
            var.set(False)
        self._set_act_hint("Список пуст — создайте новую деятельность кнопкой «Новая».")

    def _on_activity_select(self, _event=None):
        if self._act_tree_guard:
            return
        selection = self.activity_tree.selection()
        if not selection:
            return
        aid = selection[0]
        if aid == self.editing_activity:
            return
        acts = self._activities_map()
        if aid in acts:
            self._load_activity_into_form(aid)

    def _rebuild_activity_app_checks(self, selected=None):
        if selected is None:
            selected = [aid for aid, var in self.act_app_vars.items() if var.get()]
        selected = set(selected)
        for widget in self.act_apps_inner.winfo_children():
            widget.destroy()
        self.act_app_vars = {}
        catalog = self._gui_app_catalog()
        ordered = sorted(catalog.items(), key=lambda kv: not bool((kv[1] or {}).get("custom")))
        for app_id, app in ordered:
            var = tk.BooleanVar(value=app_id in selected)
            var.trace_add("write", lambda *_: self._on_act_apps_changed())
            self.act_app_vars[app_id] = var
            title = app.get("title") or app_id
            status = "" if app.get("installed") else " — не установлена"
            if app.get("custom"):
                row = tk.Frame(self.act_apps_inner, bg=CARD)
                row.pack(fill="x", anchor="w")
                ttk.Checkbutton(
                    row, text=f"{title} (своя){status}", variable=var, style="Card.TCheckbutton",
                ).pack(side="left", anchor="w", padx=2, pady=1)
                ttk.Button(
                    row, text="Удалить", width=8,
                    command=lambda a=str(app_id): self._remove_custom_app(a),
                ).pack(side="right", padx=(6, 2), pady=1)
                target = str(app.get("target") or "")
                if target:
                    shown = target if len(target) <= 64 else "…" + target[-61:]
                    ttk.Label(self.act_apps_inner, text=f"      {shown}", style="Muted.TLabel").pack(anchor="w")
            else:
                ttk.Checkbutton(
                    self.act_apps_inner, text=f"{title}{status}", variable=var, style="Card.TCheckbutton",
                ).pack(anchor="w", padx=2, pady=1)
        self.act_apps_inner.update_idletasks()
        self.act_apps_canvas.configure(scrollregion=self.act_apps_canvas.bbox("all"))
        try:
            self.act_apps_canvas.yview_moveto(0.0)
        except Exception:  # noqa: BLE001
            pass

    def _on_act_apps_changed(self):
        self._set_act_hint("Есть изменения — нажмите «Сохранить деятельность».")

    def _selected_activity_app_ids(self):
        return [app_id for app_id, var in self.act_app_vars.items() if var.get()]

    def _create_add_program_dialog(self):
        """Диалог «Добавить свою программу». Возвращает (окно, функция-отправить)."""
        dlg = tk.Toplevel(self.root)
        dlg.title("Добавить свою программу")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        try:
            dlg.grab_set()
        except Exception:  # noqa: BLE001
            pass
        title_var = tk.StringVar()
        path_var = tk.StringVar()
        body = tk.Frame(dlg, bg=BG)
        body.pack(fill="both", expand=True, padx=20, pady=16)
        ttk.Label(body, text="Название программы", style="RootMuted.TLabel").pack(anchor="w")
        title_entry = ttk.Entry(body, textvariable=title_var, width=54)
        title_entry.pack(fill="x", pady=(3, 10))
        ttk.Label(body, text="Файл программы", style="RootMuted.TLabel").pack(anchor="w")
        path_row = ttk.Frame(body, style="TFrame")
        path_row.pack(fill="x", pady=(3, 4))
        path_entry = ttk.Entry(path_row, textvariable=path_var)
        path_entry.pack(side="left", fill="x", expand=True)

        def browse():
            start = Path.home() / "Desktop"
            path = filedialog.askopenfilename(
                parent=dlg, title="Выберите программу",
                initialdir=str(start) if start.is_dir() else None,
                filetypes=[
                    ("Программы (*.exe)", "*.exe"),
                    ("Ярлыки (*.lnk)", "*.lnk"),
                    ("Все файлы", "*.*"),
                ],
            )
            if path:
                path_var.set(path)
                if not str(title_var.get()).strip():
                    title_var.set(Path(path).stem)

        ttk.Button(path_row, text="Обзор…", command=browse).pack(side="left", padx=(6, 0))
        ttk.Label(
            body,
            text="Нажмите «Обзор…» и выберите .exe (или ярлык) — название подставится из имени файла, "
                 "его можно поменять. Программа появится в списке «Программы» с пометкой «(своя)» "
                 "и сразу отметится у этой деятельности.",
            style="RootMuted.TLabel", wraplength=470, justify="left",
        ).pack(anchor="w", pady=(2, 12))

        def submit(_event=None):
            title = str(title_var.get()).strip()
            target = str(path_var.get()).strip().strip('"')
            if not target:
                messagebox.showerror("Своя программа", "Выберите файл программы — нажмите «Обзор…».", parent=dlg)
                return
            file_path = Path(target)
            if not file_path.is_file():
                messagebox.showerror("Своя программа", f"Файл не найден:\n{target}", parent=dlg)
                return
            if not title:
                title = file_path.stem
            if self._add_custom_app(title, target):
                try:
                    dlg.destroy()
                except Exception:  # noqa: BLE001
                    pass

        btns = ttk.Frame(body, style="TFrame")
        btns.pack(fill="x")
        ttk.Button(btns, text="Добавить", style="Accent.TButton", command=submit).pack(side="right")
        ttk.Button(btns, text="Отмена", command=dlg.destroy).pack(side="right", padx=(0, 8))
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.bind("<Return>", submit)
        title_entry.focus_set()
        try:
            dlg.update_idletasks()
            apply_dark_titlebar(dlg)
            x = self.root.winfo_rootx() + max(0, (self.root.winfo_width() - dlg.winfo_reqwidth()) // 2)
            y = self.root.winfo_rooty() + max(0, (self.root.winfo_height() - dlg.winfo_reqheight()) // 3)
            dlg.geometry(f"+{x}+{y}")
        except Exception:  # noqa: BLE001
            pass
        return dlg, submit

    def _open_add_program_dialog(self):
        dlg, _submit = self._create_add_program_dialog()
        try:
            dlg.wait_window()
        except Exception:  # noqa: BLE001
            pass

    def _add_custom_app(self, title=None, target=None):
        title = str(title or "").strip()
        target = str(target or "").strip().strip('"')
        if not target:
            messagebox.showerror("Своя программа", "Укажите файл программы (.exe).", parent=self.root)
            return False
        file_path = Path(target)
        if not file_path.is_file():
            messagebox.showerror("Своя программа", f"Файл не найден:\n{target}", parent=self.root)
            return False
        custom = self._custom_apps_map()
        for existing_id, raw in custom.items():
            if isinstance(raw, dict) and str(raw.get("target") or "").lower() == target.lower():
                selected = set(self._selected_activity_app_ids())
                selected.add(existing_id)
                self._rebuild_activity_app_checks(selected=selected)
                existing_title = str((raw or {}).get("title") or existing_id)
                self._set_act_hint(f"Программа «{existing_title}» уже есть в списке — отметила её.")
                return True
        if not title:
            title = file_path.stem
        processes = [file_path.name] if file_path.suffix.lower() == ".exe" else []
        n = 1
        while f"custom_app_{n}" in custom:
            n += 1
        aid = f"custom_app_{n}"
        custom[aid] = {
            "title": title,
            "target": target,
            "args": [],
            "workdir": str(file_path.parent),
            "processes": processes,
        }
        if not self._save_data():
            custom.pop(aid, None)
            return False
        selected = set(self._selected_activity_app_ids())
        selected.add(aid)
        self._rebuild_activity_app_checks(selected=selected)
        self._set_act_hint(f"Программа «{title}» добавлена и отмечена — не забудьте «Сохранить деятельность».")
        return True

    def _remove_custom_app(self, app_id=None):
        aid = str(app_id or "").strip()
        custom = self._custom_apps_map()
        raw = custom.get(aid)
        if not aid or not isinstance(raw, dict):
            return
        title = str(raw.get("title") or aid)
        if not messagebox.askyesno("Активности", f"Удалить программу «{title}» из списка своих?", parent=self.root):
            return
        acts_before = json.loads(json.dumps(self._activities_map(), ensure_ascii=False))
        custom_before = json.loads(json.dumps(custom, ensure_ascii=False))
        acts = self._activities_map()
        for act in acts.values():
            if isinstance(act, dict):
                act["apps"] = [a for a in (act.get("apps") or []) if a != aid]
        custom.pop(aid, None)
        if not self._save_data():
            self.data["apps"] = custom_before
            self.data["activities"] = acts_before
            return
        selected = set(self._selected_activity_app_ids())
        selected.discard(aid)
        self._rebuild_activity_app_checks(selected=selected)
        self._refresh_activities_tree(select_id=self.editing_activity)
        self._set_act_hint(f"Программа «{title}» удалена.")

    def _new_activity(self):
        acts = self._activities_map()
        n = 1
        while f"custom_act_{n}" in acts:
            n += 1
        aid = f"custom_act_{n}"
        acts[aid] = {
            "title": "Новая деятельность",
            "aliases": ["новая деятельность"],
            "apps": [],
            "close_games": True,
            "play_music": False,
        }
        if not self._save_data():
            acts.pop(aid, None)
            return
        self._refresh_activities_tree(select_id=aid)
        self.act_title_entry.focus_set()
        self.root.update_idletasks()
        self._set_act_hint("Заполните название, фразы и программы — затем нажмите «Сохранить деятельность».")

    def _delete_activity(self):
        aid = self.editing_activity
        if not aid:
            return
        acts = self._activities_map()
        if aid not in acts:
            return
        title = str(acts[aid].get("title") or aid)
        if len(acts) <= 1:
            messagebox.showinfo("Активности", "Нельзя удалить последнюю деятельность.", parent=self.root)
            return
        if not messagebox.askyesno("Активности", f"Удалить деятельность «{title}»?", parent=self.root):
            return
        acts_before = json.loads(json.dumps(acts, ensure_ascii=False))
        del acts[aid]
        if not self._save_data():
            self.data["activities"] = acts_before
            return
        self.editing_activity = None
        self._refresh_activities_tree()
        self._set_act_hint(f"Деятельность «{title}» удалена.")

    def _save_activity(self):
        aid = self.editing_activity
        acts = self._activities_map()
        if not aid or aid not in acts:
            messagebox.showinfo("Активности", "Выберите деятельность слева или создайте новую.", parent=self.root)
            return False
        title = str(self.var_act_title.get()).strip()
        if not title:
            messagebox.showerror("Активности", "Укажите название деятельности.", parent=self.root)
            return False
        raw_aliases = str(self.var_act_aliases.get()).replace(";", ",")
        seen = set()
        aliases = []
        for part in raw_aliases.split(","):
            alias = re.sub(r"\s+", " ", part).strip()
            if not alias:
                continue
            key = alias.lower()
            if key in seen:
                continue
            seen.add(key)
            aliases.append(alias)
        if not aliases:
            aliases = [title.lower()]
        apps = self._selected_activity_app_ids()
        old = acts.get(aid)
        old_copy = json.loads(json.dumps(old, ensure_ascii=False)) if isinstance(old, dict) else None
        acts[aid] = {
            "title": title,
            "aliases": aliases,
            "apps": apps,
            "close_games": bool(self.var_act_close_games.get()),
            "play_music": bool(self.var_act_play_music.get()),
        }
        if not self._save_data():
            if old_copy is None:
                acts.pop(aid, None)
            else:
                acts[aid] = old_copy
            return False
        self._refresh_activities_tree(select_id=aid)
        self._set_status(f"Деятельность «{title}» сохранена")
        return True

    # ------------------------------------------------------------------ настройки

    def _build_settings_tab(self):
        tab = ttk.Frame(self.notebook, style="TFrame")
        self.notebook.add(tab, text="Настройки и запуск")
        self.settings_scroll = ScrollableFrame(
            tab, bg=BG, frame_style="TFrame", inner_style="TFrame", padding=(12, 10, 12, 4),
        )
        self.settings_scroll.pack(fill="both", expand=True)
        inner = self.settings_scroll.inner
        inner.columnconfigure(0, weight=1, uniform="settings_col")
        inner.columnconfigure(1, weight=1, uniform="settings_col")

        left_col = ttk.Frame(inner, style="TFrame")
        left_col.grid(row=0, column=0, sticky="nsew", padx=(0, 6))
        right_col = ttk.Frame(inner, style="TFrame")
        right_col.grid(row=0, column=1, sticky="nsew", padx=(6, 0))

        self._build_standby_card(left_col)
        self._build_wake_card(left_col)
        self._build_sound_card(left_col)
        self._build_voice_card(right_col)
        self._build_recognition_card(right_col)

        save_row = ttk.Frame(right_col, style="TFrame")
        save_row.pack(fill="x", pady=(2, 0))
        self.btn_save_settings = ttk.Button(
            save_row, text="Сохранить настройки", style="Accent.TButton", command=self._save_settings,
        )
        self.btn_save_settings.pack(side="left")
        ttk.Label(
            save_row, text="Настройки хранятся в games.json", style="RootMuted.TLabel",
        ).pack(side="left", padx=(12, 0))

    def _settings_card(self, parent, title):
        outer = tk.Frame(parent, bg=CARD, highlightbackground=BORDER, highlightthickness=1, bd=0)
        outer.pack(fill="x", pady=(0, 10))
        inner = tk.Frame(outer, bg=CARD)
        inner.pack(fill="both", expand=True, padx=16, pady=12)
        ttk.Label(inner, text=title, style="CardTitle.TLabel").pack(anchor="w", pady=(0, 8))
        return inner

    def _check(self, parent, text, variable):
        return ttk.Checkbutton(parent, text=text, variable=variable, style="Card.TCheckbutton")

    def _build_standby_card(self, parent):
        card = self._settings_card(parent, "Режим ожидания")
        self._check(
            card, "Режим ожидания (сон): реагировать только на кодовое слово", self.var_standby_mode,
        ).pack(anchor="w", pady=3)
        self._check(
            card, "Просыпаться сразу на команду (запусти / закрой / выключи…) — без кодового слова",
            self.var_standby_wake,
        ).pack(anchor="w", pady=3)
        self._check(card, "Требовать кодовое слово всегда", self.var_require_wake).pack(anchor="w", pady=3)
        row = ttk.Frame(card, style="Card.TFrame")
        row.pack(fill="x", pady=(8, 0))
        ttk.Label(row, text="Ждать команду после кодового слова, сек", style="Card.TLabel").pack(side="left")
        ttk.Spinbox(
            row, from_=2, to=300, increment=1, textvariable=self.var_awake_sec, width=6, justify="center",
        ).pack(side="left", padx=(10, 0))
        ack_row = ttk.Frame(card, style="Card.TFrame")
        ack_row.pack(fill="x", pady=(8, 0))
        ttk.Label(ack_row, text="Ответ на кодовое слово", style="Card.TLabel").pack(side="left")
        ttk.Entry(ack_row, textvariable=self.var_wake_ack, width=18).pack(side="left", padx=(10, 0))
        ttk.Label(ack_row, text="пусто — молча", style="Muted.TLabel").pack(side="left", padx=(8, 0))
        self._check(
            card, "Автоматически запускать прослушивание при открытии приложения", self.var_auto_listen,
        ).pack(anchor="w", pady=(8, 0))
        ttk.Label(
            card,
            text="В режиме ожидания программа игнорирует всю речь, пока не услышит любое из кодовых слов "
                 "(карточка «Кодовые слова» — там можно добавить своё, например «Вася»). "
                 "Услышав его, она отвечает «Слушаю» и ждёт команду; после команды снова засыпает. "
                 "Второй пункт включайте, только если хотите просыпаться и без кодового слова.",
            style="Muted.TLabel", wraplength=430, justify="left",
        ).pack(anchor="w", pady=(8, 0))

    def _build_wake_card(self, parent):
        card = self._settings_card(parent, "Кодовые слова")
        lb_box = ttk.Frame(card, style="Card.TFrame")
        lb_box.pack(fill="x")
        self.wake_listbox = tk.Listbox(
            lb_box, height=4, bg=FIELD, fg=TEXT, selectbackground=SELECT_BG, selectforeground=SELECT_FG,
            highlightthickness=1, highlightbackground=BORDER, highlightcolor=ACCENT, relief="flat",
            bd=0, selectborderwidth=0, font=(FONT, 10), activestyle="none", exportselection=False,
        )
        wake_sb = ttk.Scrollbar(lb_box, orient="vertical", command=self.wake_listbox.yview, style="Vertical.TScrollbar")
        self.wake_listbox.configure(yscrollcommand=wake_sb.set)
        self.wake_listbox.pack(side="left", fill="both", expand=True)
        wake_sb.pack(side="right", fill="y")
        self.wake_listbox.bind("<Delete>", lambda _e: self._remove_wake_word())

        add_row = ttk.Frame(card, style="Card.TFrame")
        add_row.pack(fill="x", pady=(8, 0))
        self.wake_entry = ttk.Entry(add_row, textvariable=self.wake_entry_var)
        self.wake_entry.pack(side="left", fill="x", expand=True)
        self.wake_entry.bind("<Return>", self._on_wake_enter)
        ttk.Button(add_row, text="Добавить", command=self._add_wake_word).pack(side="left", padx=(6, 0))
        ttk.Button(add_row, text="Удалить", command=self._remove_wake_word).pack(side="left", padx=(6, 0))
        self.wake_hint_label = ttk.Label(
            card, text="", style="Card.TLabel", wraplength=430, justify="left",
        )
        self.wake_hint_label.pack(anchor="w", pady=(6, 0))
        ttk.Label(
            card,
            text="Кодовое слово произносится перед командой. Например: «Джарвис, запусти дедлок» "
                 "или «Вася, запусти дедлок». Добавленные слова сохраняются сразу и работают "
                 "вместе с остальными — перезапуск прослушивания не нужен.",
            style="Muted.TLabel", wraplength=430, justify="left",
        ).pack(anchor="w", pady=(6, 0))

    # ------------------------------------------------------------ звук: устройства

    def _build_sound_card(self, parent):
        card = self._settings_card(parent, "Звук: микрофон и наушники")
        grid = ttk.Frame(card, style="Card.TFrame")
        grid.pack(fill="x")
        grid.columnconfigure(1, weight=1)
        ttk.Label(grid, text="Микрофон", style="Card.TLabel").grid(row=0, column=0, sticky="w", padx=(0, 10), pady=4)
        self.mic_combo = ttk.Combobox(
            grid, textvariable=self.var_mic_device, values=[AUDIO_DEFAULT_LABEL], state="readonly", width=30,
        )
        self.mic_combo.grid(row=0, column=1, sticky="ew", pady=4)
        self.mic_combo.bind("<<ComboboxSelected>>", self._on_audio_combo_selected)
        self._lock_combo_wheel(self.mic_combo)
        ttk.Label(grid, text="Наушники / колонки", style="Card.TLabel").grid(
            row=1, column=0, sticky="w", padx=(0, 10), pady=4,
        )
        self.output_combo = ttk.Combobox(
            grid, textvariable=self.var_output_device, values=[AUDIO_DEFAULT_LABEL], state="readonly", width=30,
        )
        self.output_combo.grid(row=1, column=1, sticky="ew", pady=4)
        self.output_combo.bind("<<ComboboxSelected>>", self._on_audio_combo_selected)
        self._lock_combo_wheel(self.output_combo)
        row = ttk.Frame(card, style="Card.TFrame")
        row.pack(fill="x", pady=(6, 0))
        self.btn_refresh_audio = ttk.Button(
            row, text="Обновить список устройств", command=self._refresh_audio_choices,
        )
        self.btn_refresh_audio.pack(side="left")
        self.btn_check_mic = ttk.Button(
            row, text="Проверить микрофон", command=self._check_microphone,
        )
        self.btn_check_mic.pack(side="left", padx=(8, 0))
        self.audio_hint_label = ttk.Label(card, text="", style="Card.TLabel", wraplength=430, justify="left")
        self.audio_hint_label.pack(anchor="w", pady=(6, 0))
        ttk.Label(
            card,
            text="Выбор действует только для этого приложения: команды слушаются с выбранного микрофона, "
                 "а голосовые ответы звучат в выбранных наушниках или колонках. Настройки Windows, игр и "
                 "Яндекс Музыки не меняются. Сохраняется сразу и применяется без перезапуска прослушивания. "
                 "«Проверить микрофон» слушает выбранный микрофон 1 секунду и показывает, слышит ли он вас "
                 "(виртуальные устройства вроде Virtual Desktop Audio обычно молчат).",
            style="Muted.TLabel", wraplength=430, justify="left",
        ).pack(anchor="w", pady=(6, 0))

    def _block_combo_wheel(self, event):
        """Колёсико над выпадающим списком не меняет выбор, а листает страницу настроек."""
        try:
            self._on_mousewheel(event)
        except Exception:  # noqa: BLE001
            pass
        return "break"

    def _lock_combo_wheel(self, combo):
        """Запрещает ttk-списку менять значение колёсиком (иначе выбор меняется незаметно при прокрутке)."""
        try:
            combo.bind("<MouseWheel>", self._block_combo_wheel)
        except Exception:  # noqa: BLE001
            pass

    def _check_microphone(self):
        """Слушает выбранный в списке микрофон ~1.2 с и показывает, есть ли сигнал."""
        if getattr(self, "_mic_checking", False):
            return
        label = str(self.var_mic_device.get())
        idx, name = self.audio_mic_map.get(label, (None, ""))
        title = name or "по умолчанию (как в Windows)"
        self._mic_checking = True
        try:
            self.btn_check_mic.configure(state="disabled")
        except Exception:  # noqa: BLE001
            pass
        self._set_status(f"Проверяю микрофон: {title} — скажите пару слов…")
        events = self.events

        def worker():
            result = {"ok": False, "rms": 0.0, "peak": 0.0, "error": "", "label": title}
            stream = None
            try:
                import sounddevice as sd
                import numpy as np
                dev = idx
                info = sd.query_devices(dev if dev is not None else sd.default.device[0], "input")
                try:
                    stream = sd.RawInputStream(samplerate=16000, blocksize=4000, device=dev,
                                               dtype="int16", channels=1)
                    stream.start()
                    rate = 16000
                except Exception:  # noqa: BLE001
                    native = int(round(info.get("default_samplerate") or 48000)) or 48000
                    rate = native
                    stream = sd.RawInputStream(samplerate=native, blocksize=max(1024, int(native * 0.25)),
                                               device=dev, dtype="int16", channels=1)
                    stream.start()
                chunks = []
                for _ in range(5):
                    data, _overflow = stream.read(int(rate * 0.25))
                    chunks.append(bytes(data))
                raw = b"".join(chunks)
                x = np.frombuffer(raw, dtype=np.int16).astype(np.float32)
                result["rms"] = float(np.sqrt((x * x).mean())) if x.size else 0.0
                result["peak"] = float(np.abs(x).max()) if x.size else 0.0
                result["ok"] = True
            except Exception as exc:  # noqa: BLE001
                result["error"] = str(exc)
            finally:
                if stream is not None:
                    try:
                        stream.stop()
                        stream.close()
                    except Exception:  # noqa: BLE001
                        pass
            events.put(("mic_check_done", result))

        threading.Thread(target=worker, name="mic-check", daemon=True).start()

    def _on_mic_check_done(self, result):
        self._mic_checking = False
        try:
            self.btn_check_mic.configure(state="normal")
        except Exception:  # noqa: BLE001
            pass
        result = result if isinstance(result, dict) else {}
        title = str(result.get("label") or "микрофон")
        if not result.get("ok"):
            error = str(result.get("error") or "неизвестная ошибка")
            self._set_status("Микрофон не открылся")
            self._show_audio_result(f"Микрофон «{title}» не открылся: {error}")
            return
        rms = float(result.get("rms") or 0.0)
        peak = float(result.get("peak") or 0.0)
        if rms >= 30.0 and peak >= 150.0:
            self._set_status("Микрофон слышит")
            self._show_audio_result(
                f"Микрофон «{title}» слышит: уровень {int(round(rms))} (пик {int(round(peak))})."
            )
        else:
            self._set_status("Микрофон молчит")
            self._show_audio_result(
                f"Тишина: «{title}» ничего не слышит (уровень {int(round(rms))}). "
                "Скажите что-нибудь громко во время проверки; если снова тишина — это виртуальное "
                "устройство или микрофон выключен, выберите другое устройство."
            )

    def _show_audio_result(self, message):
        try:
            self.audio_hint_label.configure(text=message)
        except Exception:  # noqa: BLE001
            pass

    def _audio_choice_list(self, items, kind, idx_value, name_value, devices_raw):
        """Строит варианты списка устройств, сопоставление «метка → (номер, название)» и выбор."""
        mapping = {AUDIO_DEFAULT_LABEL: (None, "")}
        labels = [AUDIO_DEFAULT_LABEL]
        used = {AUDIO_DEFAULT_LABEL}
        wanted = re.sub(r"\s+", " ", str(name_value or "")).strip().lower()
        chosen = AUDIO_DEFAULT_LABEL
        for item in items:
            base = str(item.get("name") or f"Устройство {item.get('index')}")
            label = base
            n = 2
            while label in used:
                label = f"{base} ({n})"
                n += 1
            used.add(label)
            labels.append(label)
            try:
                idx = int(item["index"])
            except (TypeError, ValueError):
                idx = None
            mapping[label] = (idx, base)
            if wanted and chosen == AUDIO_DEFAULT_LABEL and re.sub(r"\s+", " ", base).strip().lower() == wanted:
                chosen = label
        if chosen == AUDIO_DEFAULT_LABEL and wanted:
            for label, (_idx, base) in mapping.items():
                if label == AUDIO_DEFAULT_LABEL:
                    continue
                norm = re.sub(r"\s+", " ", base).strip().lower()
                if wanted in norm or norm in wanted:
                    chosen = label
                    break
        if chosen == AUDIO_DEFAULT_LABEL and not wanted and idx_value not in (None, ""):
            try:
                want_idx = int(idx_value)
            except (TypeError, ValueError):
                want_idx = None
            if want_idx is not None:
                hit = None
                for label, (idx, _base) in mapping.items():
                    if label != AUDIO_DEFAULT_LABEL and idx == want_idx:
                        hit = label
                        break
                if hit is None:
                    for item in devices_raw or []:
                        if item.get("kind") != kind:
                            continue
                        try:
                            item_idx = int(item.get("index"))
                        except (TypeError, ValueError):
                            continue
                        if item_idx != want_idx:
                            continue
                        base = f"{item.get('name')} ({item.get('hostapi')})"
                        label = base
                        n = 2
                        while label in used:
                            label = f"{base} ({n})"
                            n += 1
                        used.add(label)
                        labels.append(label)
                        mapping[label] = (want_idx, str(item.get("name") or base))
                        hit = label
                        break
                if hit is not None:
                    chosen = hit
        missing = str(name_value or "").strip() if (wanted and chosen == AUDIO_DEFAULT_LABEL) else ""
        return labels, mapping, chosen, missing

    def _apply_audio_choices(self, settings=None):
        settings = settings if isinstance(settings, dict) else (self.data.get("settings") or {})
        inputs, outputs, devices, error = [], [], [], ""
        if vg is None:
            error = "voice_games.py не импортирован"
        else:
            try:
                info = vg.list_audio_devices()
                if info.get("ok"):
                    inputs = info.get("inputs") or []
                    outputs = info.get("outputs") or []
                    devices = info.get("devices") or []
                else:
                    error = str(info.get("error") or "список устройств недоступен")
            except Exception as exc:  # noqa: BLE001
                error = str(exc)
        prev_loading = getattr(self, "_loading_settings", False)
        self._loading_settings = True
        try:
            if error:
                self.audio_mic_map = {AUDIO_DEFAULT_LABEL: (None, "")}
                self.audio_out_map = {AUDIO_DEFAULT_LABEL: (None, "")}
                self.mic_combo.configure(values=[AUDIO_DEFAULT_LABEL])
                self.output_combo.configure(values=[AUDIO_DEFAULT_LABEL])
                self.var_mic_device.set(AUDIO_DEFAULT_LABEL)
                self.var_output_device.set(AUDIO_DEFAULT_LABEL)
                self.audio_hint_label.configure(text=f"Звуковые устройства недоступны: {error}")
                return
            mic_labels, self.audio_mic_map, mic_chosen, mic_missing = self._audio_choice_list(
                inputs, "input", settings.get("mic_device"), settings.get("mic_device_name"), devices,
            )
            out_labels, self.audio_out_map, out_chosen, out_missing = self._audio_choice_list(
                outputs, "output", settings.get("output_device"), settings.get("output_device_name"), devices,
            )
            self.mic_combo.configure(values=mic_labels)
            self.output_combo.configure(values=out_labels)
            self.var_mic_device.set(mic_chosen)
            self.var_output_device.set(out_chosen)
            self._update_audio_hint(mic_missing, out_missing)
        finally:
            self._loading_settings = prev_loading

    def _load_audio_settings_into_form(self):
        self._apply_audio_choices(self.data.get("settings") or {})

    def _update_audio_hint(self, mic_missing="", out_missing=""):
        notes = []
        if mic_missing:
            notes.append(f"Сохранённый микрофон «{mic_missing}» не найден — используется системный.")
        if out_missing:
            notes.append(f"Сохранённое устройство вывода «{out_missing}» не найдено — звук идёт на системное.")
        if not notes:
            mic = str(self.var_mic_device.get())
            out = str(self.var_output_device.get())
            mic_txt = "как в Windows" if mic == AUDIO_DEFAULT_LABEL else mic
            out_txt = "как в Windows" if out == AUDIO_DEFAULT_LABEL else out
            notes.append(f"Сейчас: микрофон — {mic_txt}; вывод — {out_txt}.")
        try:
            self.audio_hint_label.configure(text=" ".join(notes))
        except Exception:  # noqa: BLE001
            pass

    def _on_audio_combo_selected(self, _event=None):
        if getattr(self, "_loading_settings", True):
            return
        self._update_audio_hint()
        self._on_setting_changed()
        self._set_status("Сохраняю выбор звукового устройства…")

    def _refresh_audio_choices(self):
        self._apply_audio_choices(self._current_settings_snapshot())
        self._set_status("Список звуковых устройств обновлён")

    def _selected_output_device_index(self):
        label = str(self.var_output_device.get())
        idx, _name = self.audio_out_map.get(label, (None, ""))
        return idx

    def _build_voice_card(self, parent):
        card = self._settings_card(parent, "Голос")
        self._check(card, "Озвучивать ответы", self.var_voice_reply).pack(anchor="w", pady=(0, 8))
        grid = ttk.Frame(card, style="Card.TFrame")
        grid.pack(fill="x")
        grid.columnconfigure(1, weight=1)
        ttk.Label(grid, text="Движок", style="Card.TLabel").grid(row=0, column=0, sticky="w", padx=(0, 12), pady=4)
        self.engine_combo = ttk.Combobox(
            grid, textvariable=self.var_tts_engine, values=[label for _v, label in TTS_ENGINES],
            state="readonly", width=30,
        )
        self.engine_combo.grid(row=0, column=1, sticky="ew", pady=4)
        self.engine_combo.bind("<<ComboboxSelected>>", self._update_gender_hint)
        self._lock_combo_wheel(self.engine_combo)
        ttk.Label(grid, text="Голос", style="Card.TLabel").grid(row=1, column=0, sticky="w", padx=(0, 12), pady=4)
        self.voice_combo = ttk.Combobox(
            grid, textvariable=self.var_tts_voice, values=[label for _v, label in TTS_VOICES],
            state="readonly", width=30,
        )
        self.voice_combo.grid(row=1, column=1, sticky="ew", pady=4)
        self.voice_combo.bind("<<ComboboxSelected>>", self._on_voice_selected)
        self._lock_combo_wheel(self.voice_combo)
        ttk.Label(grid, text="Склонение", style="Card.TLabel").grid(row=2, column=0, sticky="w", padx=(0, 12), pady=4)
        self.gender_combo = ttk.Combobox(
            grid, textvariable=self.var_speech_gender, values=[label for _v, label in SPEECH_GENDERS],
            state="readonly", width=30,
        )
        self.gender_combo.grid(row=2, column=1, sticky="ew", pady=4)
        self.gender_combo.bind("<<ComboboxSelected>>", self._update_gender_hint)
        self._lock_combo_wheel(self.gender_combo)
        ttk.Label(grid, text="Темп речи", style="Card.TLabel").grid(row=3, column=0, sticky="w", padx=(0, 12), pady=4)
        rate_row = ttk.Frame(grid, style="Card.TFrame")
        rate_row.grid(row=3, column=1, sticky="w", pady=4)
        ttk.Spinbox(
            rate_row, from_=0.8, to=1.3, increment=0.05, textvariable=self.var_tts_rate, width=6, justify="center",
        ).pack(side="left")
        ttk.Label(rate_row, text="0.8 — медленнее, 1.3 — быстрее", style="Muted.TLabel").pack(side="left", padx=(8, 0))
        ttk.Label(grid, text="Громкость, %", style="Card.TLabel").grid(row=4, column=0, sticky="w", padx=(0, 12), pady=4)
        volume_box = ttk.Frame(grid, style="Card.TFrame")
        volume_box.grid(row=4, column=1, sticky="ew", pady=4)
        volume_box.columnconfigure(0, weight=1)
        self.volume_scale = ttk.Scale(
            volume_box, from_=0, to=200, orient="horizontal", variable=self.var_tts_volume,
            command=self._on_volume_scale, style="Volume.Horizontal.TScale", length=260,
        )
        self.volume_scale.grid(row=0, column=0, sticky="ew")
        self.volume_value_label = ttk.Label(
            volume_box, text="100%", style="Card.TLabel", width=5, anchor="e",
        )
        self.volume_value_label.grid(row=0, column=1, sticky="e", padx=(8, 0))
        volume_ticks = ttk.Frame(volume_box, style="Card.TFrame")
        volume_ticks.grid(row=1, column=0, sticky="ew", pady=(1, 0))
        volume_ticks.columnconfigure(0, weight=1)
        volume_ticks.columnconfigure(1, weight=1)
        volume_ticks.columnconfigure(2, weight=1)
        ttk.Label(volume_ticks, text="0%", style="Muted.TLabel").grid(row=0, column=0, sticky="w")
        ttk.Label(volume_ticks, text="100%", style="Muted.TLabel").grid(row=0, column=1)
        ttk.Label(volume_ticks, text="200%", style="Muted.TLabel").grid(row=0, column=2, sticky="e")
        self.var_tts_volume.trace_add("write", lambda *_: self._update_volume_label())
        self.volume_scale.bind("<ButtonRelease-1>", self._on_volume_release)
        self._update_volume_label()
        self.gender_hint_label = ttk.Label(card, text="", style="Muted.TLabel", wraplength=470, justify="left")
        self.gender_hint_label.pack(anchor="w", pady=(4, 0))

        ttk.Label(card, text="Студия голоса", style="CardTitle.TLabel").pack(anchor="w", pady=(12, 0))
        actions = ttk.Frame(card, style="Card.TFrame")
        actions.pack(fill="x", pady=(6, 0))
        actions.columnconfigure(0, weight=1)
        actions.columnconfigure(1, weight=1)
        self.btn_check_voice = ttk.Button(actions, text=VOICE_CHECK_BUTTON_TEXT, command=self._check_voice)
        self.btn_check_voice.grid(row=0, column=0, sticky="ew", padx=(0, 4))
        self.btn_record_voice = ttk.Button(actions, text=VOICE_RECORD_BUTTON_TEXT, command=self._record_voice)
        self.btn_record_voice.grid(row=0, column=1, sticky="ew", padx=(4, 0))
        self.btn_add_voice = ttk.Button(actions, text="Добавить голос из файла…", command=self._add_voice_from_file)
        self.btn_add_voice.grid(row=1, column=0, sticky="ew", padx=(0, 4), pady=(6, 0))
        self.btn_delete_voice = ttk.Button(actions, text="Удалить голос", command=self._delete_voice)
        self.btn_delete_voice.grid(row=1, column=1, sticky="ew", padx=(4, 0), pady=(6, 0))

        self.voice_hint_label = ttk.Label(card, text="", style="Capture.TLabel", wraplength=470, justify="left")
        self.voice_static_hint = ttk.Label(
            card, text=VOICE_HINT_TEXT, style="Muted.TLabel", wraplength=470, justify="left",
        )
        self.voice_static_hint.pack(anchor="w", pady=(8, 0))
        self._refresh_voice_choices()
        self._update_gender_hint()

    def _build_recognition_card(self, parent):
        card = self._settings_card(parent, "Распознавание")
        self._check(card, "Использовать GigaAM (уточнение речи)", self.var_use_gigaam).pack(anchor="w", pady=3)
        self._check(
            card, "Использовать локальную LLM (свободные формулировки)", self.var_use_llm,
        ).pack(anchor="w", pady=3)
        row = ttk.Frame(card, style="Card.TFrame")
        row.pack(fill="x", pady=(8, 0))
        ttk.Label(row, text="Тайм-аут закрытия игры, сек", style="Card.TLabel").pack(side="left")
        ttk.Spinbox(
            row, from_=1, to=30, increment=1, textvariable=self.var_close_timeout, width=6, justify="center",
        ).pack(side="left", padx=(10, 0))

    # ------------------------------------------------------------ данные

    def _normalize_data(self, data):
        if not isinstance(data, dict):
            data = {}
        settings = data.get("settings")
        if not isinstance(settings, dict):
            settings = {}
        merged = dict(GUI_DEFAULT_SETTINGS)
        if vg is not None:
            try:
                merged.update(vg.DEFAULT_SETTINGS)
            except Exception:  # noqa: BLE001
                pass
        merged.update(settings)
        words = merged.get("wake_words")
        if not isinstance(words, list):
            words = list(GUI_DEFAULT_SETTINGS["wake_words"])
        merged["wake_words"] = [str(w).strip().lower() for w in words if str(w).strip()]
        ignored = merged.get("ignored_keys")
        if not isinstance(ignored, list):
            ignored = []
        merged["ignored_keys"] = [str(k) for k in ignored if str(k).strip()]
        for key in ("mic_device", "output_device"):
            val = merged.get(key)
            if isinstance(val, bool) or val in (None, ""):
                merged[key] = None
            else:
                try:
                    merged[key] = int(val)
                except (TypeError, ValueError):
                    merged[key] = None
        for key in ("mic_device_name", "output_device_name"):
            merged[key] = str(merged.get(key) or "").strip()
        games = data.get("games")
        if not isinstance(games, dict):
            games = {}
        for game in games.values():
            if not isinstance(game, dict):
                continue
            cats = game.get("categories")
            if isinstance(cats, list):
                if vg is not None:
                    game["categories"] = vg.normalize_category_list(cats)
                else:
                    game["categories"] = [str(c).strip() for c in cats if str(c).strip()]
        data["settings"] = merged
        data["games"] = games
        default_acts = {}
        if vg is not None:
            try:
                default_acts = vg.default_activities()
            except Exception:  # noqa: BLE001
                default_acts = {}
        raw_acts = data.get("activities")
        if not isinstance(raw_acts, dict) or not raw_acts:
            raw_acts = default_acts
        acts = {}
        for aid, act in raw_acts.items():
            if not isinstance(act, dict):
                continue
            acts[str(aid)] = {
                "title": str(act.get("title") or aid).strip() or str(aid),
                "aliases": [str(x).strip() for x in (act.get("aliases") or []) if str(x).strip()],
                "apps": [str(x).strip() for x in (act.get("apps") or []) if str(x).strip()],
                "close_games": bool(act.get("close_games")),
                "play_music": bool(act.get("play_music")),
            }
        data["activities"] = acts
        apps = data.get("apps")
        data["apps"] = apps if isinstance(apps, dict) else {}
        return data

    def _read_games_file_direct(self, show_errors=True):
        try:
            with open(GAMES_FILE, "r", encoding="utf-8") as fh:
                data = json.load(fh)
            if not isinstance(data, dict):
                raise ValueError("ожидался объект JSON")
            return data
        except FileNotFoundError:
            return {"settings": {}, "games": {}}
        except Exception as exc:  # noqa: BLE001
            if show_errors:
                messagebox.showerror(
                    "Ошибка загрузки", f"Не удалось прочитать {GAMES_FILE}:\n{exc}", parent=self.root,
                )
            return {"settings": {}, "games": {}}

    def _load_initial_data(self, show_errors=True):
        if USE_ENV_FILE or vg is None:
            data = self._read_games_file_direct(show_errors)
        else:
            try:
                data, _was_empty = vg.load_or_create_games()
            except (SystemExit, Exception) as exc:  # noqa: BLE001
                if show_errors:
                    messagebox.showerror(
                        "Ошибка загрузки", f"Не удалось загрузить {GAMES_FILE}:\n{exc}", parent=self.root,
                    )
                data = self._read_games_file_direct(show_errors=False)
        self._normalize_data(data)
        self.data = data
        self.running_flags = {}
        self._sync_category_names_from_data(write_back=True)
        self._refresh_activities_tree()
        self._load_settings_into_form()
        self._update_restore_button()
        self._blank_editor()
        games = self.data.get("games") or {}
        first_key = next(iter(games), None)
        self.refresh_tree(select_key=first_key, load_editor_for=first_key or "NEW", check_status=True)
        ignored = self._ignored_keys()
        extra = f" · скрыто: {len(ignored)}" if ignored else ""
        status = f"Загружено игр: {len(games)}{extra}"
        if self.voice_missing_value:
            status += f" · голос «{self.voice_missing_value}» не найден в models\\voices"
        self._set_status(status)
        self._loading_settings = False

    def _ignored_keys(self):
        settings = self.data.get("settings") or {}
        ignored = settings.get("ignored_keys")
        if not isinstance(ignored, list):
            ignored = []
            settings["ignored_keys"] = ignored
        return ignored

    def _save_data(self, title="Ошибка сохранения"):
        try:
            if vg is None:
                raise RuntimeError("voice_games.py не импортирован")
            vg.save_json(GAMES_FILE, self.data)
            return True
        except Exception as exc:  # noqa: BLE001
            messagebox.showerror(title, f"Не удалось сохранить {GAMES_FILE}:\n{exc}", parent=self.root)
            return False

    # ------------------------------------------------------------ список игр

    def _source_label(self, key, game):
        if str(key).startswith("custom:"):
            return "Своя"
        source = str(game.get("source") or "")
        return SOURCE_LABELS.get(source, source or "—")

    def refresh_tree(self, select_key=None, load_editor_for=None, check_status=False, keep_new=False):
        games = self.data.get("games") or {}
        query = normalize_query(self.search_var.get())
        previous_selection = self.tree.selection()
        preserved = select_key
        if preserved is None and not keep_new and self.editing_key in games:
            preserved = self.editing_key
        if preserved is None and previous_selection and previous_selection[0] in games:
            preserved = previous_selection[0]
        self.suppress_select = True
        try:
            self.tree.delete(*self.tree.get_children())
            for key, game in games.items():
                if not isinstance(game, dict):
                    continue
                title = str(game.get("title") or key)
                aliases = [str(a) for a in (game.get("aliases") or []) if str(a).strip()]
                if query:
                    if vg is not None:
                        cats = vg.get_game_categories(game)
                    else:
                        cats = [str(c) for c in (game.get("categories") or []) if str(c).strip()]
                    haystack = normalize_query(title + " " + " ".join(aliases) + " " + " ".join(cats))
                    if query not in haystack:
                        continue
                installed = bool(game.get("installed", True))
                running = bool(self.running_flags.get(key, False))
                if running:
                    status, tag = "запущена", "running"
                elif installed:
                    status, tag = "установлена", "installed"
                else:
                    status, tag = "не установлена", "notinstalled"
                self.tree.insert(
                    "", "end", iid=key,
                    values=(title, len(aliases), status, self._source_label(key, game)),
                    tags=(tag,),
                )
            target = preserved if preserved in games else select_key
            if target and self.tree.exists(target):
                self.tree.selection_set(target)
                self.tree.focus(target)
                if select_key is not None:
                    self.tree.see(target)
        finally:
            self.suppress_select = False
        if load_editor_for == "NEW":
            self._blank_editor()
        elif load_editor_for:
            if self.tree.exists(load_editor_for):
                self._load_game_into_editor(load_editor_for)
            else:
                self._blank_editor()
        if check_status:
            self._start_process_status_check()

    def _on_tree_select(self, _event=None):
        if self.suppress_select:
            return
        selection = self.tree.selection()
        if not selection:
            return
        key = selection[0]
        if key == self.editing_key:
            return
        self._load_game_into_editor(key)

    def _start_process_status_check(self):
        if vg is None:
            return
        self.status_token += 1
        token = self.status_token
        games = self.data.get("games") or {}
        self.running_flags = {k: v for k, v in self.running_flags.items() if k in games}
        snapshot = [(k, dict(g)) for k, g in games.items() if isinstance(g, dict)]
        events = self.events

        def worker():
            for key, game in snapshot:
                try:
                    running = bool(vg.find_game_processes(game))
                except Exception:  # noqa: BLE001
                    running = False
                events.put(("proc_status", token, key, running))

        threading.Thread(target=worker, name="proc-status", daemon=True).start()

    def _apply_proc_status(self, token, key, running):
        if token != self.status_token:
            return
        self.running_flags[key] = running
        if not self.tree.exists(key):
            return
        game = (self.data.get("games") or {}).get(key) or {}
        installed = bool(game.get("installed", True))
        if running:
            self.tree.set(key, "status", "запущена")
            self.tree.item(key, tags=("running",))
        else:
            self.tree.set(key, "status", "установлена" if installed else "не установлена")
            self.tree.item(key, tags=("installed" if installed else "notinstalled",))

    def _update_restore_button(self):
        count = len(self._ignored_keys())
        try:
            self.btn_restore.configure(
                text=f"Вернуть скрытые ({count})",
                state="normal" if count and not self.rescan_running else "disabled",
            )
        except tk.TclError:
            pass
        try:
            self.btn_refresh.configure(state="disabled" if self.rescan_running else "normal")
        except tk.TclError:
            pass
        try:
            self.btn_autocheck.configure(
                text="Ищу игры…" if self.rescan_running else "Автопроверка игр",
                state="disabled" if self.rescan_running else "normal",
            )
        except tk.TclError:
            pass

    # ------------------------------------------------------------- редактор

    def _update_key_label(self):
        if self.editing_key is None:
            self.key_label.configure(text="Новая игра · ключ будет создан при сохранении")
            self.btn_delete_game.configure(state="disabled")
        else:
            game = (self.data.get("games") or {}).get(self.editing_key) or {}
            self.key_label.configure(
                text=f"Ключ: {self.editing_key} · {self._source_label(self.editing_key, game)}",
            )
            self.btn_delete_game.configure(state="normal")

    def _blank_editor(self):
        self.editing_key = None
        self.new_game_mode = True
        self.title_var.set("")
        self.launch_type_var.set(self.launch_type_to_label["exe"])
        self.exe_path_var.set("")
        self.args_var.set("")
        self.workdir_var.set("")
        self.steam_id_var.set("")
        self.url_var.set("")
        self.install_dir_var.set("")
        self.processes_var.set("")
        self.alias_entry_var.set("")
        self.new_category_var.set("")
        self.auto_exe_dir = ""
        self.auto_exe_name = ""
        self.aliases = []
        self._render_aliases()
        self._render_category_checks([])
        self._show_type_frame("exe")
        self._update_key_label()

    def _load_game_into_editor(self, key):
        games = self.data.get("games") or {}
        game = games.get(key)
        if not isinstance(game, dict):
            self._blank_editor()
            return
        self.editing_key = key
        self.new_game_mode = False
        self.title_var.set(str(game.get("title") or key))
        launch = game.get("launch") or {}
        ltype = str(launch.get("type") or "exe")
        if ltype not in self.launch_type_to_label:
            ltype = "exe"
        self.launch_type_var.set(self.launch_type_to_label[ltype])
        self.exe_path_var.set("")
        self.args_var.set("")
        self.workdir_var.set("")
        self.steam_id_var.set("")
        self.url_var.set("")
        if ltype == "exe":
            self.exe_path_var.set(str(launch.get("target") or ""))
            self.args_var.set(format_args(launch.get("args") or []))
            self.workdir_var.set(str(launch.get("workdir") or ""))
        elif ltype == "steam":
            self.steam_id_var.set(str(game.get("steam_id") or launch.get("target") or ""))
        elif ltype == "url":
            self.url_var.set(str(launch.get("target") or ""))
        self.install_dir_var.set(str(game.get("install_dir") or ""))
        self.processes_var.set(", ".join(str(p) for p in (game.get("processes") or []) if str(p).strip()))
        self.aliases = [str(a) for a in (game.get("aliases") or []) if str(a).strip()]
        self.alias_entry_var.set("")
        self.new_category_var.set("")
        if vg is not None:
            cats = vg.get_game_categories(game)
        else:
            cats = [str(c) for c in (game.get("categories") or []) if str(c).strip()]
        self._ensure_category_names(cats)
        self._render_category_checks(cats)
        self.auto_exe_dir = ""
        self.auto_exe_name = ""
        self._render_aliases()
        self._show_type_frame(ltype)
        self._update_key_label()

    def _sync_category_names_from_data(self, write_back=False):
        for game in (self.data.get("games") or {}).values():
            if not isinstance(game, dict):
                continue
            if write_back and not isinstance(game.get("categories"), list) and vg is not None:
                try:
                    game["categories"] = vg.default_categories_for(game.get("title", ""), "")
                except Exception:  # noqa: BLE001
                    game["categories"] = []
            if vg is not None:
                cats = vg.get_game_categories(game)
            else:
                cats = [str(c) for c in (game.get("categories") or []) if str(c).strip()]
            self._ensure_category_names(cats)
        if self.category_checks_frame is not None:
            self._render_category_checks(self._selected_categories())

    def _ensure_category_names(self, extra=None):
        for cat in list(extra or []):
            if vg is not None:
                name = vg.normalize_category_name(cat)
            else:
                name = str(cat or "").strip()
            if not name:
                continue
            if any(name.lower() == n.lower() for n in self.category_names):
                continue
            self.category_names.append(name)

    def _render_category_checks(self, selected=None):
        frame = getattr(self, "category_checks_frame", None)
        if frame is None:
            return
        current = set(selected) if selected is not None else set(self._selected_categories())
        for child in frame.winfo_children():
            child.destroy()
        self.category_vars = {}
        cols = 3
        for idx, name in enumerate(self.category_names):
            var = tk.BooleanVar(value=(name in current))
            self.category_vars[name] = var
            cb = ttk.Checkbutton(
                frame, text=name, variable=var, style="Card.TCheckbutton",
            )
            cb.grid(row=idx // cols, column=idx % cols, sticky="w", padx=(0, 14), pady=2)
        for col in range(cols):
            frame.grid_columnconfigure(col, weight=1)

    def _selected_categories(self):
        return [
            name for name in self.category_names
            if self.category_vars.get(name) is not None and self.category_vars[name].get()
        ]

    def _add_custom_category(self):
        raw = self.new_category_var.get().strip()
        if not raw:
            return
        name = vg.normalize_category_name(raw) if vg is not None else raw
        if not name:
            return
        current = self._selected_categories()
        existing = None
        for n in self.category_names:
            if n.lower() == name.lower():
                existing = n
                break
        if existing is None:
            self.category_names.append(name)
            existing = name
        if existing not in current:
            current.append(existing)
        self.new_category_var.set("")
        self._render_category_checks(current)

    def _show_type_frame(self, ltype):
        for typ, frame in self.type_frames.items():
            frame.pack_forget()
        frame = self.type_frames.get(ltype) or self.type_frames["exe"]
        frame.pack(fill="x")

    def _on_launch_type_change(self, _event=None):
        ltype = self.launch_label_to_type.get(self.launch_type_var.get(), "exe")
        self._show_type_frame(ltype)

    def _new_game(self):
        self.suppress_select = True
        try:
            selection = self.tree.selection()
            if selection:
                self.tree.selection_remove(*selection)
        finally:
            self.suppress_select = False
        self._blank_editor()
        self._set_status("Новая игра: заполните поля и нажмите «Сохранить изменения»")
        try:
            self.title_entry.focus_set()
        except tk.TclError:
            pass

    def _reset_editor(self):
        if self.editing_key is not None and self.editing_key in (self.data.get("games") or {}):
            self._load_game_into_editor(self.editing_key)
        else:
            self._blank_editor()
        self._set_status("Изменения сброшены")

    def _browse_exe(self):
        current = self.exe_path_var.get().strip().strip('"')
        initial = str(BASE_DIR)
        if current:
            parent = Path(current).parent
            if parent.is_dir():
                initial = str(parent)
        path = filedialog.askopenfilename(
            parent=self.root,
            title="Выберите файл программы",
            initialdir=initial,
            filetypes=[("Программы (*.exe)", "*.exe"), ("Все файлы", "*.*")],
        )
        if not path:
            return
        self.exe_path_var.set(path)
        if self.editing_key is None:
            new_dir = str(Path(path).parent)
            new_name = Path(path).name
            cur_dir = self.install_dir_var.get().strip()
            if not cur_dir or cur_dir == self.auto_exe_dir:
                self.install_dir_var.set(new_dir)
                self.auto_exe_dir = new_dir
            cur_proc = self.processes_var.get().strip()
            if not cur_proc or cur_proc == self.auto_exe_name:
                self.processes_var.set(new_name)
                self.auto_exe_name = new_name

    def _browse_install_dir(self):
        current = self.install_dir_var.get().strip().strip('"')
        initial = current if current and Path(current).is_dir() else str(BASE_DIR)
        path = filedialog.askdirectory(parent=self.root, title="Выберите папку игры", initialdir=initial)
        if path:
            self.install_dir_var.set(path)

    def _render_aliases(self):
        self.alias_listbox.delete(0, "end")
        for item in self.aliases:
            self.alias_listbox.insert("end", item)

    def _on_alias_enter(self, _event=None):
        self._add_alias()
        return "break"

    def _persist_aliases_for_saved_game(self):
        """Если редактируется уже сохранённая игра — сразу сохраняет алиасы на диск."""
        key = self.editing_key
        games = self.data.get("games") or {}
        if key is None or key not in games:
            return False
        expected = [alias_key(a) for a in dedupe_aliases(self.aliases)]
        self._save_game()
        saved = (self.data.get("games") or {}).get(self.editing_key)
        if not isinstance(saved, dict):
            return False
        actual = [alias_key(a) for a in dedupe_aliases(saved.get("aliases") or [])]
        return actual == expected

    def _add_alias(self):
        raw = re.sub(r"\s+", " ", self.alias_entry_var.get()).strip()
        if not raw:
            return
        key = alias_key(raw) or raw.lower()
        existing = {alias_key(a) or str(a).lower() for a in self.aliases}
        self.alias_entry_var.set("")
        if key in existing:
            self._set_status(f"Команда «{raw}» уже есть в списке")
            return
        self.aliases.append(raw)
        self._render_aliases()
        self.alias_listbox.see("end")
        if self._persist_aliases_for_saved_game():
            self._set_status(f"Команда «{raw}» сохранена — уже работает")
            return
        self._set_status(f"Добавлена команда «{raw}» — не забудьте сохранить изменения")

    def _remove_alias(self):
        selection = list(self.alias_listbox.curselection())
        if not selection:
            return
        for index in reversed(selection):
            if 0 <= index < len(self.aliases):
                del self.aliases[index]
        self._render_aliases()
        if self._persist_aliases_for_saved_game():
            self._set_status("Команда удалена и сохранена")
            return
        self._set_status("Команда удалена — не забудьте сохранить изменения")

    # ------------------------------------------- запись названия голосом

    def _find_alias_index(self, text):
        key = alias_key(text) or normalize_query(text)
        for index, item in enumerate(self.aliases):
            if (alias_key(item) or normalize_query(item)) == key:
                return index
        return -1

    def _select_alias(self, index):
        try:
            if not self.aliases:
                return
            index = max(0, min(index, len(self.aliases) - 1))
            self.alias_listbox.selection_clear(0, "end")
            self.alias_listbox.selection_set(index)
            self.alias_listbox.activate(index)
            self.alias_listbox.see(index)
        except tk.TclError:
            pass

    def _has_editor_target(self):
        if self.new_game_mode:
            return True
        key = self.editing_key
        return key is not None and key in (self.data.get("games") or {})

    def _set_alias_capturing(self, capturing):
        self.alias_capturing = bool(capturing)
        try:
            if capturing:
                self.btn_voice_alias.configure(state="disabled", text=ALIAS_BUTTON_BUSY_TEXT)
                self.alias_hint_label.configure(text="Говорите название игры…", style="Capture.TLabel")
            else:
                self.btn_voice_alias.configure(state="normal", text=ALIAS_BUTTON_TEXT)
                self.alias_hint_label.configure(text="", style="Muted.TLabel")
        except tk.TclError:
            pass

    def _on_voice_alias_click(self):
        if self.alias_capturing:
            return
        if not self._has_editor_target():
            messagebox.showinfo(
                "Голосовые команды",
                "Сначала выберите игру или нажмите „Добавить игру“",
                parent=self.root,
            )
            return
        if self._listening():
            if not messagebox.askyesno(
                "Прослушивание запущено",
                "Прослушивание запущено. Остановить его и записать название голосом?",
                parent=self.root,
            ):
                return
            self._stop_listening(manual=False)
        self._start_alias_capture()

    def _start_alias_capture(self):
        if self.alias_capturing:
            return
        script = BASE_DIR / "voice_games.py"
        if not script.is_file():
            messagebox.showerror("Запись голосом", f"Не найден файл {script}", parent=self.root)
            return
        python = self._python_exe()
        self._set_alias_capturing(True)
        self._set_status("Говорите название игры…")
        events = self.events

        def worker():
            stdout_text = ""
            stderr_text = ""
            returncode = None
            error = None
            proc = None
            try:
                proc = subprocess.Popen(
                    [str(python), "-u", str(script), "--learn-phrase"],
                    cwd=str(BASE_DIR),
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    creationflags=CREATE_NO_WINDOW if IS_WINDOWS else 0,
                )
                self.alias_proc = proc
                try:
                    stdout_text, stderr_text = proc.communicate(timeout=LEARN_PHRASE_TIMEOUT)
                except subprocess.TimeoutExpired:
                    try:
                        proc.kill()
                    except Exception:  # noqa: BLE001
                        pass
                    try:
                        stdout_text, stderr_text = proc.communicate(timeout=5)
                    except Exception:  # noqa: BLE001
                        pass
                    error = f"превышено время ожидания ({int(LEARN_PHRASE_TIMEOUT)} с)"
                returncode = proc.returncode
            except Exception as exc:  # noqa: BLE001
                error = str(exc)
            events.put((
                "alias_capture_done",
                stdout_text or "",
                stderr_text or "",
                returncode,
                error,
            ))

        threading.Thread(target=worker, name="learn-phrase", daemon=True).start()

    def _handle_alias_capture_output(self, stdout_text="", stderr_text="", returncode=None, error=None):
        text, parse_error = parse_learn_phrase_output(stdout_text)
        if text:
            self._apply_alias_capture_result(text, None)
            return True
        if error:
            message = str(error)
            if returncode not in (None, 0):
                message = f"{message} (код выхода {returncode})"
        elif returncode not in (None, 0):
            message = f"{parse_error or 'распознавание не удалось'} (код выхода {returncode})"
        else:
            message = parse_error or "распознавание не удалось"
        self._apply_alias_capture_result(None, message, stderr_text)
        return False

    def _apply_alias_capture_result(self, text, error=None, stderr_text=""):
        self._set_alias_capturing(False)
        self.alias_proc = None
        if error or not text:
            message = str(error or "распознавание не удалось")
            self._log_alias_stderr(stderr_text)
            self._set_status(f"Не удалось распознать фразу: {message}")
            if not self.closing and not self.silent:
                messagebox.showwarning(
                    "Не удалось распознать фразу",
                    f"Не удалось распознать фразу.\n\n{message}",
                    parent=self.root,
                )
            return False
        clean = re.sub(r"\s+", " ", str(text)).strip()
        if not clean:
            return self._apply_alias_capture_result(None, "распознана пустая фраза", stderr_text)
        index = self._find_alias_index(clean)
        if index >= 0:
            self._select_alias(index)
            self._set_status(f"Уже есть: «{clean}»")
            return True
        self.aliases.append(clean)
        self._render_aliases()
        self._select_alias(len(self.aliases) - 1)
        if self._persist_aliases_for_saved_game():
            self._set_status(f"Распознано: «{clean}» — добавлено и сохранено")
            return True
        self._set_status(f"Распознано: «{clean}» — добавлено в голосовые команды (не забудьте сохранить)")
        return True

    def _log_alias_stderr(self, stderr_text):
        lines = [line.rstrip() for line in str(stderr_text or "").splitlines() if line.strip()]
        if not lines:
            return
        self._append_log("")
        self._append_log(f"────────── learn-phrase · {_now_str()} ──────────")
        for line in lines[-12:]:
            self._append_log(f"[learn-phrase] {line}")

    def _selected_launch_type(self):
        return self.launch_label_to_type.get(self.launch_type_var.get(), "exe")

    def _build_launch_from_form(self, ltype):
        if ltype == "exe":
            target = self.exe_path_var.get().strip().strip('"')
            if not target:
                messagebox.showwarning("Проверка", "Укажите путь к файлу программы.", parent=self.root)
                self.exe_entry.focus_set()
                return None
            if not Path(target).is_file():
                if not messagebox.askyesno(
                    "Файл не найден",
                    f"Файл не найден:\n{target}\n\nВсё равно сохранить игру?",
                    parent=self.root,
                ):
                    return None
            launch = {"type": "exe", "target": target}
            args = split_args(self.args_var.get())
            if args:
                launch["args"] = args
            workdir = self.workdir_var.get().strip().strip('"')
            if workdir:
                launch["workdir"] = workdir
            return launch
        if ltype == "steam":
            steam_id = self.steam_id_var.get().strip()
            if not steam_id.isdigit():
                messagebox.showwarning(
                    "Проверка", "Steam ID должен состоять только из цифр.", parent=self.root,
                )
                self.steam_entry.focus_set()
                return None
            return {"type": "steam", "target": steam_id}
        url = self.url_var.get().strip()
        if not url:
            messagebox.showwarning("Проверка", "Укажите ссылку или протокол запуска.", parent=self.root)
            self.url_entry.focus_set()
            return None
        return {"type": "url", "target": url}

    def _save_game(self):
        title = re.sub(r"\s+", " ", self.title_var.get()).strip()
        if not title:
            messagebox.showwarning("Проверка", "Введите название игры.", parent=self.root)
            self.title_entry.focus_set()
            return
        ltype = self._selected_launch_type()
        launch = self._build_launch_from_form(ltype)
        if launch is None:
            return

        games = self.data.setdefault("games", {})
        is_new = self.editing_key is None or self.editing_key not in games
        key = self.editing_key if not is_new else unique_custom_key(games, title)
        old = games.get(key) if not is_new else None

        install_dir = self.install_dir_var.get().strip().strip('"')
        processes = parse_processes(self.processes_var.get())
        aliases = dedupe_aliases(self.aliases)
        categories = self._selected_categories()
        if not aliases:
            fallback = ""
            if vg is not None:
                try:
                    fallback = vg.normalize_text(title)
                except Exception:  # noqa: BLE001
                    fallback = ""
            aliases = [fallback or title.lower()]

        if is_new:
            if not install_dir and ltype == "exe":
                install_dir = str(Path(launch["target"]).parent)
            if not processes and ltype == "exe":
                processes = [Path(launch["target"]).name]
            game = {
                "title": title,
                "source": "manual",
                "install_dir": install_dir,
                "launch": launch,
                "processes": processes,
                "aliases": aliases,
                "categories": categories,
                "installed": True,
            }
            if ltype == "steam":
                game["steam_id"] = launch["target"]
        else:
            game = dict(old) if isinstance(old, dict) else {}
            old_launch = game.get("launch") if isinstance(game.get("launch"), dict) else {}
            if old_launch.get("type") == ltype:
                for extra_key in ("epic_url", "launcher_exe", "fallback_exe", "auto_confirm", "game_exe"):
                    if extra_key in old_launch and extra_key not in launch:
                        launch[extra_key] = old_launch[extra_key]
            game["title"] = title
            game["launch"] = launch
            if install_dir:
                game["install_dir"] = install_dir
            else:
                game["install_dir"] = ""
            game["processes"] = processes
            game["aliases"] = aliases
            game["categories"] = categories
            if ltype == "steam":
                game["steam_id"] = launch["target"]
            else:
                game.pop("steam_id", None)
            game.setdefault("source", "manual")
            game.setdefault("installed", True)

        if not self._ensure_listening_stopped_for_save():
            return

        games[key] = game
        if not self._save_data():
            if is_new:
                games.pop(key, None)
            elif old is not None:
                games[key] = old
            return
        self.editing_key = key
        self.refresh_tree(select_key=key, load_editor_for=key, check_status=True)
        self._set_status(f"Сохранено: {title}")

    def _delete_game(self):
        key = self.editing_key
        games = self.data.get("games") or {}
        if key is None or key not in games:
            return
        game = games.get(key) or {}
        title = str(game.get("title") or key)
        is_custom = str(key).startswith("custom:")
        if is_custom:
            message = f"Удалить игру «{title}»?\n\nИгра будет полностью удалена из списка."
        else:
            message = f"Удалить игру «{title}»?\n\nИгра скрыта; её можно вернуть кнопкой „Вернуть скрытые“."
        if not messagebox.askyesno("Удалить игру", message, parent=self.root):
            return
        if not self._ensure_listening_stopped_for_save():
            return

        removed = games.pop(key)
        settings = self.data.setdefault("settings", {})
        ignored = self._ignored_keys()
        added_ignored = False
        if is_custom:
            if key in ignored:
                ignored.remove(key)
        else:
            if key not in ignored:
                ignored.append(key)
                added_ignored = True
        if not self._save_data():
            games[key] = removed
            if added_ignored and key in ignored:
                ignored.remove(key)
            return
        self.editing_key = None
        remaining = self.data.get("games") or {}
        visible = [k for k in self.tree.get_children() if k != key and k in remaining]
        next_key = visible[0] if visible else next(iter(remaining), None)
        self.refresh_tree(select_key=next_key, load_editor_for=next_key or "NEW", check_status=True)
        self._update_restore_button()
        if is_custom:
            self._set_status(f"Игра «{title}» удалена")
        else:
            self._set_status(f"Игра «{title}» скрыта · вернуть можно кнопкой „Вернуть скрытые“")

    # ---------------------------------------------------- прослушивание

    def _listening(self):
        return self.proc is not None and self.proc.poll() is None

    def _python_exe(self):
        for candidate in (
            BASE_DIR / "runtime" / "python" / "python.exe",
            BASE_DIR / ".venv" / "Scripts" / "python.exe",
        ):
            if candidate.is_file():
                return candidate
        return Path(sys.executable)

    def _toggle_listening(self):
        if self._listening():
            self._stop_listening()
        else:
            self._start_listening()

    def _maybe_autostart_listening(self):
        """При открытии приложения сразу включает прослушивание (если не отключено в настройках)."""
        if self.closing or self.silent or self._listening():
            return
        if os.environ.get("VOICE_GAMES_NO_AUTOSTART"):
            return
        settings = (self.data or {}).get("settings") or {}
        if not bool(settings.get("auto_listen", True)):
            return
        self._start_listening()
        self._set_status("Прослушивание запущено автоматически")

    def _start_listening(self):
        if self._listening():
            return
        script = BASE_DIR / "voice_games.py"
        if not script.is_file():
            messagebox.showerror("Ошибка запуска", f"Не найден файл {script}", parent=self.root)
            return
        python = self._python_exe()
        try:
            proc = subprocess.Popen(
                [str(python), "-u", str(script)],
                cwd=str(BASE_DIR),
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                bufsize=1,
                creationflags=CREATE_NO_WINDOW if IS_WINDOWS else 0,
            )
        except Exception as exc:  # noqa: BLE001
            messagebox.showerror("Ошибка запуска", f"Не удалось запустить прослушивание:\n{exc}", parent=self.root)
            return
        self.proc = proc
        threading.Thread(target=self._reader, args=(proc,), name="listener-reader", daemon=True).start()
        self._append_log("")
        self._append_log(f"────────── Запуск прослушивания · {_now_str()} ──────────")
        self._update_listen_ui()
        self._set_status("Прослушивание запущено")

    def _reader(self, proc):
        marker = getattr(vg, "EMERGENCY_MARKER", "@@VOICE_GAMES_EMERGENCY@@") if vg is not None else "@@VOICE_GAMES_EMERGENCY@@"
        try:
            for line in proc.stdout:
                text = line.rstrip("\r\n")
                if text.strip() == marker:
                    self.events.put(("emergency_exit", proc))
                else:
                    self.events.put(("log", text))
        except Exception as exc:  # noqa: BLE001
            self.events.put(("log", f"[ошибка чтения вывода: {exc}]"))
        finally:
            try:
                proc.stdout.close()
            except Exception:  # noqa: BLE001
                pass
            try:
                code = proc.wait(timeout=2)
            except Exception:  # noqa: BLE001
                code = None
            self.events.put(("listener_exit", proc, code))

    def _stop_listening(self, manual=True, log=True):
        proc = self.proc
        self.proc = None
        if proc is None:
            return
        try:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    try:
                        proc.wait(timeout=2)
                    except Exception:  # noqa: BLE001
                        pass
        except Exception as exc:  # noqa: BLE001
            self._append_log(f"[ошибка остановки процесса: {exc}]")
        if log:
            self._append_log("")
            self._append_log(f"────────── Прослушивание остановлено · {_now_str()} ──────────")
        self._update_listen_ui()
        if manual and not self.closing:
            self._set_status("Прослушивание остановлено")

    def _update_listen_ui(self):
        listening = self._listening()
        try:
            if listening:
                self.listen_btn.configure(text="■ Остановить", style="Danger.TButton")
                self.indicator_label.configure(text="● Слушает", fg=SUCCESS)
            else:
                self.listen_btn.configure(text="▶ Запустить прослушивание", style="Accent.TButton")
                self.indicator_label.configure(text="● Остановлено", fg=TEXT_FAINT)
        except tk.TclError:
            pass

    def _ensure_listening_stopped_for_save(self):
        # Прослушивание не останавливаем: voice_games.py сам перечитывает games.json,
        # поэтому новые кодовые слова, алиасы и громкость работают без перезапуска.
        return True

    # ------------------------------------------------------- лог и события

    def _append_log(self, line):
        if self.closing:
            return
        try:
            self.log_text.configure(state="normal")
            self.log_text.insert("end", line + "\n")
            total = int(self.log_text.index("end-1c").split(".")[0])
            if total > MAX_LOG_LINES:
                self.log_text.delete("1.0", f"{total - MAX_LOG_LINES + 1}.0")
            self.log_text.see("end")
            self.log_text.configure(state="disabled")
        except tk.TclError:
            pass

    def _set_status(self, text):
        try:
            self.status_label.configure(text=text)
        except tk.TclError:
            pass

    def _poll_events(self):
        if self.closing:
            return
        try:
            while True:
                event = self.events.get_nowait()
                kind = event[0]
                if kind == "log":
                    self._append_log(event[1])
                elif kind == "emergency_exit":
                    _, proc = event
                    if self.proc is None or self.proc is proc:
                        self.proc = None
                        try:
                            self.root.withdraw()
                        except Exception:  # noqa: BLE001
                            pass
                        self.close()
                        return
                elif kind == "listener_exit":
                    _, proc, code = event
                    if self.proc is proc:
                        self.proc = None
                        self._append_log("")
                        self._append_log(f"────────── Прослушивание завершено (код {code}) · {_now_str()} ──────────")
                        self._update_listen_ui()
                        self._set_status("Прослушивание завершено")
                elif kind == "proc_status":
                    _, token, key, running = event
                    self._apply_proc_status(token, key, running)
                elif kind == "tts_result":
                    ok, error = event[1], event[2]
                    voice = event[3] if len(event) > 3 else None
                    self._on_tts_result(ok, error, voice)
                elif kind == "mic_check_done":
                    self._on_mic_check_done(event[1] if len(event) > 1 else {})
                elif kind == "voice_record_done":
                    (
                        _, name, target_path, stdout_text, stderr_text,
                        returncode, error, stale_wav,
                    ) = event
                    self._on_voice_record_done(
                        name, target_path, stdout_text, stderr_text, returncode, error, stale_wav,
                    )
                elif kind == "alias_capture_done":
                    _, stdout_text, stderr_text, returncode, error = event
                    self._handle_alias_capture_output(stdout_text, stderr_text, returncode, error)
                elif kind == "rescan_done":
                    _, restore_hidden, fresh, error, report, autocheck = event
                    self._on_rescan_done(
                        restore_hidden, fresh, error, report=report, autocheck=autocheck,
                    )
                elif kind == "status":
                    self._set_status(event[1])
        except queue.Empty:
            pass
        except Exception as exc:  # noqa: BLE001
            self._append_log(f"[ошибка обработки события: {exc}]")
        if not self.closing:
            try:
                self.after_id = self.root.after(100, self._poll_events)
            except tk.TclError:
                pass

    def _on_mousewheel(self, event):
        widget = self.root.winfo_containing(event.x_root, event.y_root)
        while widget is not None:
            if isinstance(widget, (tk.Listbox, tk.Text)):
                return
            scrollable = getattr(widget, "scrollable_frame", None)
            if scrollable is not None:
                first, last = scrollable.canvas.yview()
                if first > 0.0 or last < 1.0:
                    delta = -1 if event.delta > 0 else 1
                    steps = max(1, abs(int(event.delta)) // 120)
                    scrollable.canvas.yview_scroll(delta * steps, "units")
                return
            widget = getattr(widget, "master", None)

    # --------------------------------------------------------- сканирование

    def _rescan(self, restore_hidden=False, autocheck=False):
        if self.rescan_running or vg is None:
            return
        if not self._ensure_listening_stopped_for_save():
            return
        self.rescan_running = True
        self._update_restore_button()
        if autocheck:
            self._set_status("Автопроверка игр: ищу Steam, Epic, GOG, EA, Ubisoft, Battle.net и другие…")
        else:
            self._set_status("Сканирую игры…")
        events = self.events

        def worker():
            try:
                if autocheck:
                    fresh, report = vg.discover_all_with_report()
                else:
                    fresh = vg.discover_all()
                    report = None
                events.put(("rescan_done", restore_hidden, fresh, None, report, autocheck))
            except Exception as exc:  # noqa: BLE001
                events.put(("rescan_done", restore_hidden, None, str(exc), None, autocheck))

        threading.Thread(target=worker, name="rescan", daemon=True).start()

    def _autocheck_games(self):
        self._rescan(autocheck=True)

    def _restore_hidden(self):
        if not self._ignored_keys():
            return
        self._rescan(restore_hidden=True)

    def _on_rescan_done(self, restore_hidden, fresh, error, report=None, autocheck=False):
        self.rescan_running = False
        self._update_restore_button()
        if self.closing:
            return
        title = "Автопроверка игр" if autocheck else "Обновление списка"
        if error:
            messagebox.showerror(title, f"Не удалось просканировать игры:\n{error}", parent=self.root)
            self._set_status("Ошибка автопроверки игр" if autocheck else "Ошибка обновления списка")
            return
        before_keys = set((self.data.get("games") or {}).keys())
        try:
            if restore_hidden:
                self.data.setdefault("settings", {})["ignored_keys"] = []
            vg.merge_games(self.data, fresh)
        except Exception as exc:  # noqa: BLE001
            messagebox.showerror(title, f"Не удалось объединить список игр:\n{exc}", parent=self.root)
            self._set_status("Ошибка обновления списка")
            return
        saved = self._save_data()
        games = self.data.get("games") or {}
        current = self.editing_key if self.editing_key in games else None
        if current is None:
            current = next(iter(games), None)
        self.refresh_tree(select_key=current, load_editor_for=current or "NEW", check_status=True)
        self._update_restore_button()
        ignored = self._ignored_keys()
        if not saved:
            return
        extra = f" · скрыто: {len(ignored)}" if ignored else ""
        if autocheck:
            new_keys = [key for key in games.keys() if key not in before_keys]
            new_titles = [str((games.get(key) or {}).get("title") or key) for key in new_keys]
            installed = sum(1 for g in games.values() if isinstance(g, dict) and g.get("installed", True))
            parts = []
            for row in report or []:
                found = int(row.get("found") or 0)
                inst = int(row.get("installed") or 0)
                if not found and not inst:
                    continue
                label = SOURCE_LABELS.get(str(row.get("source") or ""), row.get("label") or row.get("source") or "—")
                if found != inst:
                    parts.append(f"{label}: {inst} (всего {found})")
                else:
                    parts.append(f"{label}: {inst}")
            summary = f"Найдено игр: {len(games)} (установлено {installed})"
            if parts:
                summary += "\n" + ", ".join(parts)
            if new_titles:
                shown = ", ".join(new_titles[:8]) + ("…" if len(new_titles) > 8 else "")
                summary += f"\n\nНовых игр: {len(new_titles)} — {shown}"
            else:
                summary += "\n\nНовых игр не найдено — список актуален."
            self._set_status(
                f"Автопроверка завершена · установлено {installed} из {len(games)} · новых {len(new_titles)}{extra}"
            )
            try:
                self._append_log("────────── Автопроверка игр ──────────")
                for line in summary.splitlines():
                    if line.strip():
                        self._append_log(line)
            except Exception:  # noqa: BLE001
                pass
            if not self.silent:
                messagebox.showinfo("Автопроверка игр", summary, parent=self.root)
        elif restore_hidden:
            self._set_status(f"Скрытые игры возвращены · всего игр: {len(games)}{extra}")
        else:
            self._set_status(f"Список обновлён · всего игр: {len(games)}{extra}")

    # ------------------------------------------------------ студия голоса

    def _selected_voice_value(self):
        label = self.var_tts_voice.get()
        value = self.voice_label_to_val.get(label)
        if value:
            return value
        if label in self.voice_val_to_label:
            return label
        return None

    def _refresh_voice_choices(self, preferred_value=None):
        """Пересканирует models\\voices и обновляет список голосов, сохраняя выбор."""
        current_value = preferred_value if preferred_value is not None else self._selected_voice_value()
        entries = build_voice_entries()
        known = {entry["value"].lower(): entry for entry in entries}
        if current_value:
            entry = known.get(str(current_value).lower())
            resolved = entry["value"] if entry else None
            if resolved is None and ":" not in str(current_value):
                matches = [
                    item["value"] for item in entries
                    if item.get("kind") in ("clone", "piper")
                    and str(item.get("name") or "").lower() == str(current_value).lower()
                ]
                if len(matches) == 1:
                    resolved = matches[0]
            if resolved is None:
                resolved = str(current_value)
                entries.append({
                    "value": resolved,
                    "label": f"{resolved} (не найден)",
                    "kind": "missing",
                    "name": resolved,
                    "paths": [],
                })
            current_value = resolved
        else:
            current_value = "baya"
        self.voice_entries = entries
        self.voice_label_to_val = {entry["label"]: entry["value"] for entry in entries}
        self.voice_val_to_label = {entry["value"]: entry["label"] for entry in entries}
        self.voice_meta = {entry["value"]: entry for entry in entries}
        try:
            self.voice_combo.configure(values=[entry["label"] for entry in entries])
            self.var_tts_voice.set(self.voice_val_to_label.get(current_value, entries[0]["label"]))
        except tk.TclError:
            pass
        meta = self.voice_meta.get(current_value) or {}
        self.voice_missing_value = current_value if meta.get("kind") == "missing" else None
        self._update_voice_controls()
        return current_value

    def _on_voice_selected(self, _event=None):
        self._update_voice_controls()
        self._update_gender_hint()

    def _selected_speech_gender(self):
        return self.gender_label_to_val.get(self.var_speech_gender.get(), "auto")

    def _effective_speech_gender(self):
        if vg is None:
            return "female"
        return vg.resolve_speech_gender({
            "speech_gender": self._selected_speech_gender(),
            "tts_voice": self._selected_voice_value() or "baya",
            "tts_engine": self.engine_label_to_val.get(self.var_tts_engine.get(), "auto"),
        })

    def _update_gender_hint(self, _event=None):
        label = getattr(self, "gender_hint_label", None)
        if label is None:
            return
        if vg is None:
            try:
                label.configure(text="")
            except tk.TclError:
                pass
            return
        try:
            choice = self._selected_speech_gender()
            gender = self._effective_speech_gender()
            ru = vg.GENDER_LABELS_RU.get(gender, gender)
            if choice == "auto":
                label.configure(text=f"Авто по голосу: сейчас {ru} род.")
            else:
                label.configure(text=f"Выбрано: {ru} род.")
        except tk.TclError:
            pass

    def _update_volume_label(self):
        label = getattr(self, "volume_value_label", None)
        if label is None:
            return
        try:
            value = float(self.var_tts_volume.get())
        except (tk.TclError, TypeError, ValueError):
            value = 100.0
        value = min(200.0, max(0.0, value))
        try:
            label.configure(text=f"{int(round(value))}%")
        except tk.TclError:
            pass

    def _on_volume_scale(self, _value=None):
        self._update_volume_label()

    def _update_voice_controls(self):
        busy = bool(self.tts_checking or self.voice_recording)
        value = self._selected_voice_value()
        meta = self.voice_meta.get(value or "") or {}
        can_delete = (not busy) and meta.get("kind") in ("clone", "piper")
        try:
            self.btn_check_voice.configure(
                state="disabled" if busy else "normal",
                text=VOICE_CHECK_BUSY_TEXT if self.tts_checking else VOICE_CHECK_BUTTON_TEXT,
            )
            self.btn_record_voice.configure(
                state="disabled" if busy else "normal",
                text=VOICE_RECORD_BUSY_TEXT if self.voice_recording else VOICE_RECORD_BUTTON_TEXT,
            )
            self.btn_add_voice.configure(state="disabled" if busy else "normal")
            self.btn_delete_voice.configure(state="normal" if can_delete else "disabled")
        except (tk.TclError, AttributeError):
            pass

    def _set_voice_hint(self, text):
        try:
            if text:
                self.voice_hint_label.configure(text=text)
                self.voice_hint_label.pack(anchor="w", pady=(8, 0), before=self.voice_static_hint)
            else:
                self.voice_hint_label.configure(text="")
                self.voice_hint_label.pack_forget()
        except tk.TclError:
            pass

    def _voiceclone_python_exe(self):
        candidate = BASE_DIR / ".venv_voiceclone" / "Scripts" / "python.exe"
        if candidate.is_file():
            return candidate
        return None

    def _ask_voice_name(self, title, prompt, initial):
        raw = simpledialog.askstring(title, prompt, initialvalue=initial, parent=self.root)
        if raw is None:
            return None
        name, error = validate_voice_name(raw)
        if error:
            messagebox.showwarning(title, error, parent=self.root)
            return None
        return name

    def _record_voice(self):
        if self.voice_recording or self.tts_checking:
            return
        name = self._ask_voice_name(
            "Записать голос",
            "Имя голоса (латиница, цифры, «_» и «-»):",
            "myvoice",
        )
        if not name:
            return
        folder = VOICES_DIR / name
        loose_wav = VOICES_DIR / f"{name}.wav"
        if folder.exists() or loose_wav.exists():
            if not messagebox.askyesno(
                "Голос уже существует",
                f"Голос «{name}» уже существует. Перезаписать запись?",
                parent=self.root,
            ):
                return
        script = BASE_DIR / "voice_games.py"
        if not script.is_file():
            messagebox.showerror("Запись голоса", f"Не найден файл {script}", parent=self.root)
            return
        if self._listening():
            if not messagebox.askyesno(
                "Прослушивание запущено",
                "Остановить прослушивание, чтобы записать голос?",
                parent=self.root,
            ):
                return
            self._stop_listening(manual=False)
        target = folder / "reference.wav"
        try:
            folder.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            messagebox.showerror(
                "Запись голоса", f"Не удалось создать папку {folder}:\n{exc}", parent=self.root,
            )
            return
        self._start_voice_recording(name, target, loose_wav if loose_wav.exists() else None)

    def _start_voice_recording(self, name, target_path, stale_wav=None):
        python = self._python_exe()
        script = BASE_DIR / "voice_games.py"
        busy_text = f"Говорите в микрофон… (~{int(RECORD_SAMPLE_SECONDS)} секунд)"
        self.voice_recording = True
        self._set_voice_hint(busy_text)
        self._update_voice_controls()
        self._set_status(busy_text)
        events = self.events
        timeout = RECORD_SAMPLE_TIMEOUT
        seconds = RECORD_SAMPLE_SECONDS
        stale_text = str(stale_wav) if stale_wav else None

        def worker():
            stdout_text = ""
            stderr_text = ""
            returncode = None
            error = None
            proc = None
            try:
                proc = subprocess.Popen(
                    [
                        str(python), "-u", str(script),
                        "--record-sample", str(target_path),
                        "--record-seconds", str(seconds),
                    ],
                    cwd=str(BASE_DIR),
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    creationflags=CREATE_NO_WINDOW if IS_WINDOWS else 0,
                )
                self.record_proc = proc
                try:
                    stdout_text, stderr_text = proc.communicate(timeout=timeout)
                except subprocess.TimeoutExpired:
                    try:
                        proc.kill()
                    except Exception:  # noqa: BLE001
                        pass
                    try:
                        stdout_text, stderr_text = proc.communicate(timeout=5)
                    except Exception:  # noqa: BLE001
                        pass
                    error = f"превышено время ожидания записи ({int(timeout)} с)"
                returncode = proc.returncode
            except Exception as exc:  # noqa: BLE001
                error = str(exc)
            events.put((
                "voice_record_done",
                name,
                str(target_path),
                stdout_text or "",
                stderr_text or "",
                returncode,
                error,
                stale_text,
            ))

        threading.Thread(target=worker, name="record-sample", daemon=True).start()

    def _log_voice_stderr(self, prefix, stderr_text):
        lines = [line.rstrip() for line in str(stderr_text or "").splitlines() if line.strip()]
        if not lines:
            return
        self._append_log("")
        self._append_log(f"────────── {prefix} · {_now_str()} ──────────")
        for line in lines[-12:]:
            self._append_log(f"[{prefix}] {line}")

    def _on_voice_record_done(
        self, name, target_path, stdout_text="", stderr_text="", returncode=None, error=None, stale_wav=None,
    ):
        self.voice_recording = False
        self.record_proc = None
        self._set_voice_hint("")
        self._update_voice_controls()
        path, parse_error = parse_record_sample_output(stdout_text)
        message = None
        if error:
            message = str(error)
            if returncode not in (None, 0):
                message = f"{message} (код выхода {returncode})"
        elif parse_error or not path:
            message = parse_error or "запись не удалась"
            if returncode not in (None, 0):
                message = f"{message} (код выхода {returncode})"
        else:
            try:
                recorded = Path(path)
                if not recorded.is_file() or recorded.stat().st_size <= 0:
                    message = "файл записи не создан"
            except OSError as exc:
                message = f"не удалось проверить файл записи: {exc}"
        if message:
            self._log_voice_stderr("record-sample", stderr_text)
            self._set_status(f"Не удалось записать голос: {message}")
            if not self.closing and not self.silent:
                messagebox.showwarning(
                    "Не удалось записать голос",
                    f"Не удалось записать голос «{name}».\n\n{message}",
                    parent=self.root,
                )
            return False
        if stale_wav:
            try:
                Path(stale_wav).unlink(missing_ok=True)
            except OSError:
                pass
        self._append_log(f"[голос] записан образец: {path}")
        self._refresh_voice_choices(preferred_value=f"clone:{name}")
        self._set_status(
            f"Голос «{name}» записан — нажмите „Проверить голос“ или сохраните настройки "
            "(для XTTS первый синтез ~40 с)"
        )
        return True

    def _add_voice_from_file(self):
        if self.voice_recording or self.tts_checking:
            return
        path = filedialog.askopenfilename(
            parent=self.root,
            title="Добавить голос из файла",
            filetypes=[
                ("Голос Piper (*.onnx)", "*.onnx"),
                ("Запись голоса (*.wav)", "*.wav"),
                ("Все файлы (*.*)", "*.*"),
            ],
        )
        if not path:
            return
        src = Path(path)
        ext = src.suffix.lower()
        if ext == ".onnx":
            self._import_piper_voice(src)
        elif ext == ".wav":
            self._import_wav_voice(src)
        else:
            messagebox.showwarning(
                "Добавить голос из файла",
                "Поддерживаются файлы .onnx (голос Piper) и .wav (запись голоса для клона XTTS).",
                parent=self.root,
            )

    def _import_piper_voice(self, src):
        config = _find_onnx_config(src)
        if config is None or not config.is_file():
            messagebox.showwarning(
                "Добавить голос Piper",
                f"Рядом с файлом {src.name} нужен файл настроек {src.name}.json.\n\n"
                "Скачайте пару файлов <голос>.onnx и <голос>.onnx.json с huggingface.co/rhasspy/piper-voices.",
                parent=self.root,
            )
            return
        default_name = suggest_voice_name(src.stem)
        name = self._ask_voice_name(
            "Добавить голос Piper",
            "Имя голоса (латиница, цифры, «_» и «-»):",
            default_name,
        )
        if not name:
            return
        try:
            VOICES_DIR.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            messagebox.showerror(
                "Добавить голос Piper", f"Не удалось создать папку {VOICES_DIR}:\n{exc}", parent=self.root,
            )
            return
        target_onnx = VOICES_DIR / f"{name}.onnx"
        target_json = VOICES_DIR / f"{name}.onnx.json"
        same_files = (
            src.resolve() == target_onnx.resolve() and config.resolve() == target_json.resolve()
        )
        if (target_onnx.exists() or target_json.exists()) and not same_files:
            if not messagebox.askyesno(
                "Голос уже существует",
                f"Голос Piper «{name}» уже существует. Перезаписать?",
                parent=self.root,
            ):
                return
        try:
            if src.resolve() != target_onnx.resolve():
                shutil.copy2(str(src), str(target_onnx))
            if config.resolve() != target_json.resolve():
                shutil.copy2(str(config), str(target_json))
        except Exception as exc:  # noqa: BLE001
            messagebox.showerror(
                "Добавить голос Piper", f"Не удалось скопировать файлы голоса:\n{exc}", parent=self.root,
            )
            return
        self._append_log(f"[голос] добавлен Piper: {target_onnx}")
        self._refresh_voice_choices(preferred_value=f"piper:{name}")
        self._set_status(
            f"Голос Piper «{name}» добавлен — нажмите „Проверить голос“ или сохраните настройки"
        )

    def _import_wav_voice(self, src):
        duration, read_error = read_wav_duration(src)
        if read_error or duration is None:
            messagebox.showwarning(
                "Добавить запись голоса",
                f"Файл не читается как WAV:\n{read_error or 'неизвестная ошибка'}",
                parent=self.root,
            )
            return
        if duration < WAV_MIN_SECONDS:
            messagebox.showwarning(
                "Добавить запись голоса",
                f"Запись слишком короткая: {duration:.1f} с. Для клона нужно не меньше "
                f"{WAV_MIN_SECONDS:g} с (рекомендуется {int(WAV_RECOMMENDED_MIN)}–{int(WAV_RECOMMENDED_MAX)} с).",
                parent=self.root,
            )
            return
        if duration < WAV_RECOMMENDED_MIN or duration > WAV_RECOMMENDED_MAX:
            if not messagebox.askyesno(
                "Длительность записи",
                f"Длительность записи {duration:.1f} с. Для клона XTTS рекомендуется "
                f"{int(WAV_RECOMMENDED_MIN)}–{int(WAV_RECOMMENDED_MAX)} с.\n\nВсё равно добавить?",
                parent=self.root,
            ):
                return
        if src.name.lower() == "reference.wav":
            default_name = suggest_voice_name(src.parent.name)
        else:
            default_name = suggest_voice_name(src.stem)
        name = self._ask_voice_name(
            "Добавить запись голоса",
            "Имя голоса (латиница, цифры, «_» и «-»):",
            default_name,
        )
        if not name:
            return
        folder = VOICES_DIR / name
        target = folder / "reference.wav"
        loose_wav = VOICES_DIR / f"{name}.wav"
        if folder.exists() or loose_wav.exists():
            if not messagebox.askyesno(
                "Голос уже существует",
                f"Голос «{name}» уже существует. Перезаписать?",
                parent=self.root,
            ):
                return
        try:
            folder.mkdir(parents=True, exist_ok=True)
            if src.resolve() != target.resolve():
                shutil.copy2(str(src), str(target))
        except Exception as exc:  # noqa: BLE001
            messagebox.showerror(
                "Добавить запись голоса", f"Не удалось скопировать запись голоса:\n{exc}", parent=self.root,
            )
            return
        if loose_wav.exists() and loose_wav.resolve() != src.resolve():
            try:
                loose_wav.unlink()
            except OSError:
                pass
        self._append_log(f"[голос] добавлен клон (XTTS): {target}")
        self._refresh_voice_choices(preferred_value=f"clone:{name}")
        self._set_status(
            f"Голос «{name}» (клон XTTS) добавлен — нажмите „Проверить голос“ или сохраните настройки"
        )

    def _delete_voice(self):
        if self.voice_recording or self.tts_checking:
            return
        value = self._selected_voice_value()
        meta = self.voice_meta.get(value or "") or {}
        kind = meta.get("kind")
        name = meta.get("name") or ""
        if kind not in ("clone", "piper"):
            return
        what = "клон XTTS" if kind == "clone" else "голос Piper"
        if not messagebox.askyesno(
            "Удалить голос",
            f"Удалить голос «{name}» ({what})?\n\nФайлы голоса будут удалены из models\\voices.",
            parent=self.root,
        ):
            return
        ok, message = delete_user_voice(value)
        if not ok:
            messagebox.showwarning(
                "Удалить голос", f"Не удалось удалить голос «{name}»:\n{message}", parent=self.root,
            )
            self._set_status(f"Не удалось удалить голос «{name}»")
            self._refresh_voice_choices(preferred_value=value)
            return
        self._append_log(f"[голос] удалён {value}: {message}")
        self._refresh_voice_choices(preferred_value="baya")
        self._set_status(f"Голос «{name}» удалён · выбран baya")

    # ---------------------------------------------------------- настройки

    def _num(self, value, default):
        try:
            return float(value)
        except (TypeError, ValueError):
            return float(default)

    def _fmt_rate(self, value):
        text = f"{float(value):.2f}".rstrip("0").rstrip(".")
        return text or "1"

    def _render_wake_words(self):
        self.wake_listbox.delete(0, "end")
        for word in self.wake_words:
            self.wake_listbox.insert("end", word)
        self._update_wake_hint()

    def _update_wake_hint(self):
        label = getattr(self, "wake_hint_label", None)
        if label is None:
            return
        words = [str(w).strip() for w in getattr(self, "wake_words", []) if str(w).strip()]
        try:
            if words:
                label.configure(text="Сейчас работают: " + ", ".join(words) + ". Любое из них подходит.")
            else:
                label.configure(text="Список пуст — добавьте хотя бы одно кодовое слово.")
        except tk.TclError:
            pass

    def _load_settings_into_form(self):
        prev_loading = getattr(self, "_loading_settings", False)
        self._loading_settings = True
        try:
            self._load_settings_into_form_inner()
        finally:
            self._loading_settings = prev_loading

    def _load_settings_into_form_inner(self):
        settings = self.data.get("settings") or {}
        self.var_standby_mode.set(bool(settings.get("standby_mode", True)))
        self.var_standby_wake.set(bool(settings.get("standby_wake_on_command", False)))
        self.var_require_wake.set(bool(settings.get("require_wake_word", False)))
        awake = int(self._num(settings.get("standby_awake_sec", 30), 30))
        self.var_awake_sec.set(str(min(300, max(2, awake))))
        self.var_wake_ack.set(str(settings.get("wake_ack", "Слушаю") or ""))
        self.var_auto_listen.set(bool(settings.get("auto_listen", True)))
        words = settings.get("wake_words")
        if not isinstance(words, list):
            words = []
        self.wake_words = dedupe_aliases([str(w).lower() for w in words])
        self._render_wake_words()
        self.var_voice_reply.set(bool(settings.get("voice_reply", True)))
        engine = str(settings.get("tts_engine") or "auto")
        self.var_tts_engine.set(self.engine_val_to_label.get(engine, TTS_ENGINES[0][1]))
        voice = str(settings.get("tts_voice") or "baya").strip() or "baya"
        self._refresh_voice_choices(preferred_value=voice)
        rate = min(1.3, max(0.8, self._num(settings.get("tts_rate", 1.0), 1.0)))
        self.var_tts_rate.set(self._fmt_rate(rate))
        volume = self._num(settings.get("tts_volume", 1.0), 1.0)
        if vg is not None:
            volume = vg.clamp_tts_volume(volume)
        else:
            volume = min(2.0, max(0.0, float(volume)))
        self.var_tts_volume.set(float(int(round(volume * 100))))
        if vg is not None:
            gender = vg.normalize_speech_gender(settings.get("speech_gender", "auto"))
        else:
            gender = str(settings.get("speech_gender") or "auto").strip().lower()
        self.var_speech_gender.set(self.gender_val_to_label.get(gender, SPEECH_GENDERS[0][1]))
        self._update_gender_hint()
        self.var_use_gigaam.set(bool(settings.get("use_gigaam", True)))
        self.var_use_llm.set(bool(settings.get("use_llm", True)))
        timeout = int(self._num(settings.get("close_timeout_sec", 5), 5))
        self.var_close_timeout.set(str(min(30, max(1, timeout))))
        self._load_audio_settings_into_form()

    def _on_wake_enter(self, _event=None):
        self._add_wake_word()
        return "break"

    def _persist_wake_words(self):
        settings = self.data.setdefault("settings", {})
        settings["wake_words"] = dedupe_aliases([str(w).lower() for w in self.wake_words])
        return self._save_data()

    def _add_wake_word(self):
        raw = re.sub(r"\s+", " ", self.wake_entry_var.get()).strip().lower()
        self.wake_entry_var.set("")
        if not raw:
            return
        key = alias_key(raw) or raw
        existing = {alias_key(w) or w for w in self.wake_words}
        if key in existing:
            self._set_status(f"Кодовое слово «{raw}» уже есть в списке")
            return
        self.wake_words.append(raw)
        self._render_wake_words()
        self.wake_listbox.see("end")
        if self._persist_wake_words():
            self._set_status(
                f"Кодовое слово «{raw}» сохранено и работает: {', '.join(self.wake_words)}"
            )
        else:
            self._set_status(f"Не удалось сохранить кодовое слово «{raw}»")

    def _remove_wake_word(self):
        selection = list(self.wake_listbox.curselection())
        if not selection:
            return
        for index in reversed(selection):
            if 0 <= index < len(self.wake_words):
                del self.wake_words[index]
        self._render_wake_words()
        if self._persist_wake_words():
            active = ", ".join(self.wake_words) or "нет"
            self._set_status(f"Кодовое слово удалено — сохранено. Сейчас работают: {active}")
        else:
            self._set_status("Не удалось сохранить список кодовых слов")

    def _parse_spin(self, var, cast, low, high, label):
        raw = str(var.get()).strip().replace(",", ".")
        try:
            value = int(float(raw)) if cast == "int" else float(raw)
        except (TypeError, ValueError):
            messagebox.showwarning("Проверка настроек", f"Поле «{label}»: введите число.", parent=self.root)
            return None
        if value < low:
            value = low
        if value > high:
            value = high
        if cast == "float":
            value = round(float(value), 2)
        return value

    RESTART_SETTINGS_KEYS = (
        "tts_voice", "tts_engine", "tts_rate", "voice_reply", "use_gigaam", "use_llm",
    )

    def _on_volume_release(self, _event=None):
        self._on_setting_changed()

    def _on_setting_changed(self, *_args):
        if (not getattr(self, "_autosave_enabled", False)
                or getattr(self, "_loading_settings", True) or self.closing):
            return
        if self._settings_autosave_after is not None:
            try:
                self.root.after_cancel(self._settings_autosave_after)
            except Exception:  # noqa: BLE001
                pass
        self._settings_autosave_after = self.root.after(250, self._autosave_settings)

    def _current_settings_snapshot(self):
        settings = self.data.get("settings") or {}
        try:
            rate = float(str(self.var_tts_rate.get()).strip().replace(",", "."))
        except (tk.TclError, TypeError, ValueError):
            rate = float(settings.get("tts_rate", 1.0) or 1.0)
        rate = round(min(1.3, max(0.8, rate)), 2)
        try:
            volume_pct = int(round(float(self.var_tts_volume.get())))
        except (tk.TclError, TypeError, ValueError):
            volume_pct = int(round(float(settings.get("tts_volume", 1.0) or 0.0) * 100))
        volume_pct = max(0, min(200, volume_pct))
        try:
            awake = int(float(str(self.var_awake_sec.get()).strip().replace(",", ".")))
        except (tk.TclError, TypeError, ValueError):
            awake = int(settings.get("standby_awake_sec", 30) or 30)
        awake = max(2, min(300, awake))
        try:
            timeout = int(float(str(self.var_close_timeout.get()).strip().replace(",", ".")))
        except (tk.TclError, TypeError, ValueError):
            timeout = int(settings.get("close_timeout_sec", 5) or 5)
        timeout = max(1, min(30, timeout))
        mic_label = str(self.var_mic_device.get())
        mic_idx, mic_name = self.audio_mic_map.get(mic_label, (None, ""))
        out_label = str(self.var_output_device.get())
        out_idx, out_name = self.audio_out_map.get(out_label, (None, ""))
        return {
            "standby_mode": bool(self.var_standby_mode.get()),
            "standby_wake_on_command": bool(self.var_standby_wake.get()),
            "require_wake_word": bool(self.var_require_wake.get()),
            "standby_awake_sec": awake,
            "wake_ack": re.sub(r"\s+", " ", str(self.var_wake_ack.get() or "")).strip(),
            "auto_listen": bool(self.var_auto_listen.get()),
            "wake_words": dedupe_aliases([w.lower() for w in self.wake_words]),
            "voice_reply": bool(self.var_voice_reply.get()),
            "tts_engine": self.engine_label_to_val.get(self.var_tts_engine.get(), "auto"),
            "tts_voice": self._selected_voice_value() or "baya",
            "tts_rate": rate,
            "tts_volume": round(volume_pct / 100.0, 2),
            "speech_gender": self._selected_speech_gender(),
            "use_gigaam": bool(self.var_use_gigaam.get()),
            "use_llm": bool(self.var_use_llm.get()),
            "close_timeout_sec": timeout,
            "mic_device": mic_idx,
            "mic_device_name": str(mic_name or ""),
            "output_device": out_idx,
            "output_device_name": str(out_name or ""),
        }

    def _needs_listener_restart(self, old_settings, new_settings):
        return any(old_settings.get(k) != new_settings.get(k) for k in self.RESTART_SETTINGS_KEYS)

    def _restart_listening_for_settings(self):
        if not self._listening():
            return False
        self._stop_listening(manual=False, log=False)
        self._start_listening()
        return True

    def _autosave_settings(self):
        self._settings_autosave_after = None
        if self.closing or getattr(self, "_loading_settings", True):
            return
        settings = self.data.setdefault("settings", {})
        old = dict(settings)
        values = self._current_settings_snapshot()
        if all(old.get(k) == v for k, v in values.items()):
            return
        settings.update(values)
        if not self._save_data():
            settings.clear()
            settings.update(old)
            return
        if self._listening() and self._needs_listener_restart(old, values):
            self._restart_listening_for_settings()
            self._set_status("Настройки сохранены · прослушивание перезапущено")
        else:
            if old.get("tts_voice") != values.get("tts_voice"):
                status = "Голос сохранён"
            elif old.get("speech_gender") != values.get("speech_gender"):
                status = "Тембр/склонение сохранены"
            elif old.get("tts_volume") != values.get("tts_volume"):
                status = f"Громкость сохранена: {int(round(float(values['tts_volume']) * 100))}%"
            elif (old.get("mic_device") != values.get("mic_device")
                  or old.get("mic_device_name") != values.get("mic_device_name")):
                status = "Микрофон сохранён: " + (values.get("mic_device_name") or "по умолчанию")
            elif (old.get("output_device") != values.get("output_device")
                  or old.get("output_device_name") != values.get("output_device_name")):
                status = "Звук сохранён: вывод — " + (values.get("output_device_name") or "по умолчанию")
            else:
                status = "Настройки сохранены автоматически"
            self._set_status(status)

    def _flush_settings_on_close(self):
        job = self._settings_autosave_after
        self._settings_autosave_after = None
        if job is not None:
            try:
                self.root.after_cancel(job)
            except Exception:  # noqa: BLE001
                pass
        if (not getattr(self, "_autosave_enabled", False)
                or getattr(self, "_loading_settings", True) or not isinstance(getattr(self, "data", None), dict)):
            return
        try:
            values = self._current_settings_snapshot()
            settings = self.data.setdefault("settings", {})
            if any(settings.get(k) != v for k, v in values.items()):
                settings.update(values)
                self._save_data()
        except Exception:  # noqa: BLE001
            pass

    def _save_settings(self):
        awake = self._parse_spin(self.var_awake_sec, "int", 2, 300, "Ждать команду после кодового слова")
        if awake is None:
            return
        rate = self._parse_spin(self.var_tts_rate, "float", 0.8, 1.3, "Темп речи")
        if rate is None:
            return
        timeout = self._parse_spin(self.var_close_timeout, "int", 1, 30, "Тайм-аут закрытия игры")
        if timeout is None:
            return
        if self._settings_autosave_after is not None:
            try:
                self.root.after_cancel(self._settings_autosave_after)
            except Exception:  # noqa: BLE001
                pass
            self._settings_autosave_after = None
        values = self._current_settings_snapshot()
        values["standby_awake_sec"] = awake
        values["tts_rate"] = rate
        values["close_timeout_sec"] = timeout
        settings = self.data.setdefault("settings", {})
        old = dict(settings)
        settings.update(values)
        if not self._save_data():
            settings.clear()
            settings.update(old)
            return
        self._load_settings_into_form()
        if self._listening() and self._needs_listener_restart(old, values):
            self._restart_listening_for_settings()
            self._set_status("Настройки сохранены · прослушивание перезапущено")
        else:
            self._set_status("Настройки сохранены")

    def _check_voice(self):
        if self.tts_checking or self.voice_recording:
            return
        if vg is None:
            messagebox.showerror("Проверка голоса", "voice_games.py не импортирован.", parent=self.root)
            return
        voice = self._selected_voice_value() or "baya"
        kind, _name = split_voice_id(voice)
        if kind in ("clone", "piper"):
            worker_script = BASE_DIR / "clone_tts_worker.py"
            python = self._voiceclone_python_exe()
            if python is None:
                messagebox.showerror(
                    "Проверка голоса",
                    "Не найден интерпретатор клонирования голосов:\n"
                    f"{BASE_DIR / '.venv_voiceclone' / 'Scripts' / 'python.exe'}",
                    parent=self.root,
                )
                return
            timeout = VOICECLONE_CHECK_TIMEOUT
            if kind == "clone":
                busy_status = "Проверяю голос (XTTS может загружаться 30–40 с)…"
            else:
                busy_status = "Проверяю голос…"
        else:
            worker_script = BASE_DIR / "tts_worker.py"
            python = self._python_exe()
            timeout = TTS_CHECK_TIMEOUT
            busy_status = "Проверяю голос…"
        if not worker_script.is_file():
            messagebox.showerror("Проверка голоса", f"Не найден файл {worker_script}", parent=self.root)
            return
        try:
            rate = float(str(self.var_tts_rate.get()).replace(",", "."))
        except (TypeError, ValueError):
            rate = 1.0
        rate = min(1.3, max(0.8, round(rate, 2)))
        try:
            volume_pct = float(str(self.var_tts_volume.get()).replace(",", "."))
        except (TypeError, ValueError):
            volume_pct = 100.0
        volume = max(0.0, min(2.0, round(volume_pct / 100.0, 2)))
        text = "Привет! Я готова слушать команды."
        if vg is not None:
            text = vg.apply_speech_gender(text, self._effective_speech_gender())
        self.tts_checking = True
        self._update_voice_controls()
        self._set_voice_hint(busy_status)
        self._set_status(busy_status)
        events = self.events
        out_index = self._selected_output_device_index()
        worker_env = os.environ.copy()
        if out_index is not None:
            worker_env["TTS_OUTPUT_DEVICE"] = str(out_index)

        def worker():
            proc = None
            error = None
            try:
                proc = subprocess.Popen(
                    [str(python), "-u", str(worker_script)],
                    cwd=str(BASE_DIR),
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.DEVNULL,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    bufsize=1,
                    creationflags=CREATE_NO_WINDOW if IS_WINDOWS else 0,
                    env=worker_env,
                )
                self.tts_proc = proc
                lines = queue.Queue()

                def read_stdout():
                    try:
                        for line in proc.stdout:
                            lines.put(line)
                    except Exception:  # noqa: BLE001
                        pass
                    finally:
                        lines.put(None)

                threading.Thread(target=read_stdout, name="tts-check-reader", daemon=True).start()
                payload = {"cmd": "say", "text": text, "voice": voice, "rate": rate, "volume": volume}
                if out_index is not None:
                    payload["output_device"] = out_index
                proc.stdin.write(json.dumps(payload, ensure_ascii=False) + "\n")
                proc.stdin.flush()
                try:
                    line = lines.get(timeout=timeout)
                except queue.Empty:
                    raise TimeoutError(f"голосовой движок не ответил за {int(timeout)} секунд")
                if line is None:
                    raise RuntimeError("голосовой движок завершился без ответа")
                try:
                    response = json.loads(line)
                except ValueError as exc:
                    raise RuntimeError(f"некорректный ответ движка: {exc}")
                if not response.get("ok"):
                    raise RuntimeError(str(response.get("error") or "неизвестная ошибка"))
                try:
                    proc.stdin.write(json.dumps({"cmd": "quit"}) + "\n")
                    proc.stdin.flush()
                    proc.wait(timeout=5)
                except Exception:  # noqa: BLE001
                    pass
            except Exception as exc:  # noqa: BLE001
                error = str(exc)
            finally:
                if proc is not None:
                    try:
                        if proc.poll() is None:
                            proc.terminate()
                            try:
                                proc.wait(timeout=2)
                            except Exception:  # noqa: BLE001
                                proc.kill()
                                try:
                                    proc.wait(timeout=2)
                                except Exception:  # noqa: BLE001
                                    pass
                    except Exception:  # noqa: BLE001
                        pass
                    if self.tts_proc is proc:
                        self.tts_proc = None
                events.put(("tts_result", error is None, error or "", voice))

        threading.Thread(target=worker, name="tts-check", daemon=True).start()

    def _on_tts_result(self, ok, error, voice=None):
        self.tts_checking = False
        self._set_voice_hint("")
        self._update_voice_controls()
        if ok:
            self._set_status("Голос проверен — фраза должна была прозвучать")
        else:
            self._set_status("Ошибка проверки голоса")
            if not self.closing and not self.silent:
                messagebox.showwarning("Проверка голоса", f"Не удалось озвучить фразу:\n{error}", parent=self.root)

    # --------------------------------------------------------------- закрытие

    def close(self):
        if self.closing:
            return
        try:
            self._flush_settings_on_close()
        except Exception:  # noqa: BLE001
            pass
        self.closing = True
        if self.after_id is not None:
            try:
                self.root.after_cancel(self.after_id)
            except Exception:  # noqa: BLE001
                pass
            self.after_id = None
        try:
            self._stop_listening(manual=False, log=False)
        except Exception:  # noqa: BLE001
            pass
        proc = self.alias_proc
        self.alias_proc = None
        if proc is not None:
            try:
                if proc.poll() is None:
                    proc.kill()
            except Exception:  # noqa: BLE001
                pass
        proc = self.record_proc
        self.record_proc = None
        if proc is not None:
            try:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait(timeout=2)
            except Exception:  # noqa: BLE001
                pass
        proc = self.tts_proc
        self.tts_proc = None
        if proc is not None:
            try:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=2)
                    except Exception:  # noqa: BLE001
                        proc.kill()
            except Exception:  # noqa: BLE001
                pass
        try:
            self.root.destroy()
        except Exception:  # noqa: BLE001
            pass


def count_widgets(widget):
    total = 1
    try:
        children = widget.winfo_children()
    except Exception:  # noqa: BLE001
        children = []
    for child in children:
        total += count_widgets(child)
    return total


def run_self_test(app):
    root = app.root
    root.update_idletasks()
    root.update()
    tabs = app.notebook.tabs()
    tab_names = [app.notebook.tab(tab, "text") for tab in tabs]
    for index in range(len(tabs)):
        app.notebook.select(index)
        root.update_idletasks()
        root.update()
    app.notebook.select(0)
    root.update_idletasks()
    root.update()

    style = ttk.Style(root)
    theme_checks = {
        "root_bg": str(root.cget("bg")).lower() == BG.lower(),
        "theme_clam": str(style.theme_use()) == "clam",
        "frame_bg": str(style.lookup("TFrame", "background")).lower() == BG.lower(),
        "card_bg": str(style.lookup("Card.TFrame", "background")).lower() == CARD.lower(),
        "tree_bg": str(style.lookup("Treeview", "fieldbackground")).lower() == TREE_BG.lower(),
        "entry_bg": str(style.lookup("TEntry", "fieldbackground")).lower() == INPUT_BG.lower(),
        "log_bg": str(app.log_text.cget("bg")).lower() == LOG_BG.lower(),
        "alias_bg": str(app.alias_listbox.cget("bg")).lower() == FIELD.lower(),
        "wake_bg": str(app.wake_listbox.cget("bg")).lower() == FIELD.lower(),
    }
    theme_ok = all(theme_checks.values())
    failed_checks = [name for name, passed in theme_checks.items() if not passed]

    combo_popdown_ok = False
    try:
        settings_index = tab_names.index("Настройки и запуск") if "Настройки и запуск" in tab_names else 0
        app.notebook.select(settings_index)
        root.update_idletasks()
        root.update()
        popdown = root.tk.call("ttk::combobox::PopdownWindow", str(app.engine_combo))
        listbox_path = str(popdown) + ".f.l"
        combo_bg = str(root.tk.call(listbox_path, "cget", "-background")).lower()
        combo_fg = str(root.tk.call(listbox_path, "cget", "-foreground")).lower()
        combo_popdown_ok = combo_bg == INPUT_BG.lower() and combo_fg == TEXT.lower()
        root.tk.call("destroy", popdown)
    except Exception:  # noqa: BLE001
        combo_popdown_ok = False
    app.notebook.select(0)
    root.update_idletasks()
    root.update()

    parse_ok = (
        parse_learn_phrase_output('{"ok": true, "text": "дедлок"}') == ("дедлок", None)
        and parse_learn_phrase_output('  {"ok": false, "error": "Речь не распознана"}\n')
        == (None, "Речь не распознана")
        and parse_learn_phrase_output("не json")[0] is None
        and parse_learn_phrase_output('[learn] шум\n{"ok": true, "text": "контра"}')
        == ("контра", None)
    )

    voice_values = [entry["value"] for entry in app.voice_entries]
    has_fixture_voices = (
        "clone:test_voice" in voice_values
        and "piper:dmitri" in voice_values
        and "piper:irina" in voice_values
    )
    voice_list_ok = "baya" in voice_values and (
        not has_fixture_voices
        or (
            app.voice_val_to_label.get("clone:test_voice") == "test_voice — клон (XTTS)"
            and app.voice_val_to_label.get("piper:dmitri") == "dmitri — Piper"
        )
    )
    saved_settings = dict(app.data.get("settings") or {})
    voice_select_ok = False
    try:
        clone_ok = True
        piper_ok = True
        short_ok = True
        if has_fixture_voices:
            settings_copy = dict(saved_settings)
            settings_copy["tts_voice"] = "clone:test_voice"
            app.data["settings"] = settings_copy
            app._load_settings_into_form()
            clone_ok = (
                app._selected_voice_value() == "clone:test_voice"
                and app.var_tts_voice.get() == "test_voice — клон (XTTS)"
                and str(app.btn_delete_voice.cget("state")) == "normal"
            )
            settings_copy = dict(saved_settings)
            settings_copy["tts_voice"] = "piper:dmitri"
            app.data["settings"] = settings_copy
            app._load_settings_into_form()
            piper_ok = app._selected_voice_value() == "piper:dmitri"
        settings_copy = dict(saved_settings)
        settings_copy["tts_voice"] = "baya"
        app.data["settings"] = settings_copy
        app._load_settings_into_form()
        silero_ok = (
            app._selected_voice_value() == "baya"
            and str(app.btn_delete_voice.cget("state")) == "disabled"
        )
        settings_copy = dict(saved_settings)
        settings_copy["tts_voice"] = "clone:no_such_voice"
        app.data["settings"] = settings_copy
        app._load_settings_into_form()
        missing_ok = (
            app._selected_voice_value() == "clone:no_such_voice"
            and app.var_tts_voice.get() == "clone:no_such_voice (не найден)"
            and str(app.btn_delete_voice.cget("state")) == "disabled"
        )
        if has_fixture_voices:
            settings_copy = dict(saved_settings)
            settings_copy["tts_voice"] = "test_voice"
            app.data["settings"] = settings_copy
            app._load_settings_into_form()
            short_ok = app._selected_voice_value() == "clone:test_voice"
        voice_select_ok = clone_ok and piper_ok and silero_ok and missing_ok and short_ok
    finally:
        app.data["settings"] = saved_settings
        app._load_settings_into_form()
        root.update_idletasks()
        root.update()

    voice_helpers_ok = (
        validate_voice_name(" MyVoice ") == ("myvoice", None)
        and validate_voice_name("")[0] is None
        and validate_voice_name("плохое имя")[0] is None
        and validate_voice_name("ok-name_1") == ("ok-name_1", None)
        and suggest_voice_name("ru_RU-dmitri-medium") == "dmitri"
        and suggest_voice_name("irina") == "irina"
        and parse_record_sample_output(
            '{"ok": true, "path": "C:/x/reference.wav", "duration": 12.0, "samplerate": 48000}'
        ) == ("C:/x/reference.wav", None)
        and parse_record_sample_output('{"ok": false, "error": "Микрофон молчит"}')
        == (None, "Микрофон молчит")
        and parse_record_sample_output("not json")[0] is None
        and split_voice_id("clone:myvoice") == ("clone", "myvoice")
        and split_voice_id("piper:dmitri") == ("piper", "dmitri")
        and split_voice_id("baya") == ("silero", "baya")
    )

    speech_gender_helpers_ok = True
    if vg is not None:
        speech_gender_helpers_ok = (
            vg.voice_gender("aidar") == "male"
            and vg.voice_gender("piper:dmitri") == "male"
            and vg.voice_gender("baya") == "female"
            and vg.voice_gender("piper:irina") == "female"
            and vg.resolve_speech_gender({"tts_voice": "aidar", "speech_gender": "auto"}) == "male"
            and vg.resolve_speech_gender({"tts_voice": "baya", "speech_gender": "auto"}) == "female"
            and vg.resolve_speech_gender({"tts_voice": "baya", "speech_gender": "male"}) == "male"
            and vg.apply_speech_gender("Привет! Я готова слушать команды.", "male")
            == "Привет! Я готов слушать команды."
            and vg.apply_speech_gender("Привет! Я готова слушать команды.", "neutral")
            == "Привет! Могу слушать команды."
            and vg.apply_speech_gender("Не нашла игру «X».", "male") == "Не нашёл игру «X»."
            and vg.apply_speech_gender("Пока ничего не запускала.", "neutral")
            == "Пока ничего не запущено."
        )

    gender_gui_ok = False
    try:
        settings_copy = dict(saved_settings)
        settings_copy["tts_voice"] = "aidar"
        settings_copy["speech_gender"] = "auto"
        app.data["settings"] = settings_copy
        app._load_settings_into_form()
        auto_ok = (
            app._selected_speech_gender() == "auto"
            and app.var_speech_gender.get() == "Авто (по голосу)"
            and app._effective_speech_gender() == "male"
            and "мужское" in app.gender_hint_label.cget("text")
        )
        settings_copy = dict(saved_settings)
        settings_copy["tts_voice"] = "aidar"
        settings_copy["speech_gender"] = "neutral"
        app.data["settings"] = settings_copy
        app._load_settings_into_form()
        neutral_ok = (
            app._selected_speech_gender() == "neutral"
            and app.var_speech_gender.get() == "Нейтральный"
            and app._effective_speech_gender() == "neutral"
            and "нейтральное" in app.gender_hint_label.cget("text")
        )
        gender_gui_ok = auto_ok and neutral_ok and hasattr(app, "gender_combo")
    except Exception:  # noqa: BLE001
        gender_gui_ok = False
    finally:
        app.data["settings"] = saved_settings
        app._load_settings_into_form()
        root.update_idletasks()
        root.update()

    volume_gui_ok = False
    try:
        settings_copy = dict(saved_settings)
        settings_copy["tts_volume"] = 1.5
        app.data["settings"] = settings_copy
        app._load_settings_into_form()
        loaded_ok = (
            hasattr(app, "volume_scale")
            and abs(float(app.var_tts_volume.get()) - 150.0) < 0.01
            and str(app.volume_value_label.cget("text")) == "150%"
            and round(float(str(app.volume_scale.cget("from")))) == 0
            and round(float(str(app.volume_scale.cget("to")))) == 200
        )
        app.var_tts_volume.set(200.0)
        max_ok = str(app.volume_value_label.cget("text")) == "200%"
        app.var_tts_volume.set(0.0)
        zero_ok = str(app.volume_value_label.cget("text")) == "0%"
        app.var_tts_volume.set(100.0)
        mid_ok = str(app.volume_value_label.cget("text")) == "100%"
        volume_gui_ok = loaded_ok and max_ok and zero_ok and mid_ok
    except Exception:  # noqa: BLE001
        volume_gui_ok = False
    finally:
        app.data["settings"] = saved_settings
        app._load_settings_into_form()
        root.update_idletasks()
        root.update()

    wake_hint_ok = False
    try:
        wake_hint_ok = (
            hasattr(app, "wake_hint_label")
            and "джарвис" in str(app.wake_hint_label.cget("text")).lower()
        )
    except Exception:  # noqa: BLE001
        wake_hint_ok = False

    category_helpers_ok = True
    if vg is not None:
        category_helpers_ok = (
            "метроидвании" in vg.default_categories_for("Hollow Knight")
            and "рогалики" in vg.default_categories_for("Noita")
            and vg.default_categories_for("Silver Palace")[:1] == ["гачи"]
            and vg.category_match_text("давай в рогалики") == "рогалики"
            and vg.category_match_text("хочу поиграть в мобу") == "MOBA"
            and vg.category_match_text("давай в метроидвании") == "метроидвании"
            and vg.category_match_text("во что поиграть из батл рояля") == "батл-рояль"
        )

    app._set_alias_capturing(True)
    busy_ok = (
        str(app.btn_voice_alias.cget("state")) == "disabled"
        and str(app.btn_voice_alias.cget("text")) == ALIAS_BUTTON_BUSY_TEXT
    )
    app._set_alias_capturing(False)
    button_ok = (
        busy_ok
        and str(app.btn_voice_alias.cget("state")) == "normal"
        and str(app.btn_voice_alias.cget("text")) == ALIAS_BUTTON_TEXT
    )
    autocheck_button_ok = False
    try:
        autocheck_button_ok = (
            hasattr(app, "btn_autocheck")
            and "автопроверка" in str(app.btn_autocheck.cget("text")).lower()
            and hasattr(vg, "discover_all_with_report")
        )
    except Exception:  # noqa: BLE001
        autocheck_button_ok = False

    app._new_game()
    root.update_idletasks()
    root.update()
    alias_add_ok = app._handle_alias_capture_output('{"ok": true, "text": "дедлок"}')
    alias_add_ok = alias_add_ok and tuple(app.alias_listbox.get(0, "end")) == ("дедлок",)
    alias_dedup_ok = app._handle_alias_capture_output('{"ok": true, "text": "  ДедЛок "}')
    alias_dedup_ok = alias_dedup_ok and tuple(app.alias_listbox.get(0, "end")) == ("дедлок",)
    app._new_game()
    root.update_idletasks()
    root.update()

    games = app.data.get("games") or {}
    keys = list(games.keys())
    if keys:
        app.refresh_tree(select_key=keys[0], load_editor_for=keys[0], check_status=False)
        root.update_idletasks()
        root.update()
    widgets = count_widgets(root)
    editor_ok = True
    if keys:
        first_title = str(games[keys[0]].get("title") or "")
        editor_ok = app.editing_key == keys[0] and app.title_var.get() == first_title
    category_gui_ok = False
    try:
        app._new_game()
        app._render_category_checks(["рогалики", "сюжетные"])
        sel_ok = app._selected_categories() == ["рогалики", "сюжетные"]
        app.new_category_var.set("тест-категория")
        app._add_custom_category()
        custom_ok = (
            "тест-категория" in app.category_names
            and "тест-категория" in app._selected_categories()
        )
        category_gui_ok = sel_ok and custom_ok
    except Exception:  # noqa: BLE001
        category_gui_ok = False
    finally:
        try:
            if "тест-категория" in app.category_names:
                app.category_names.remove("тест-категория")
            app._new_game()
        except Exception:  # noqa: BLE001
            pass
    activities_ok = False
    try:
        acts = app._activities_map()
        catalog = app._gui_app_catalog()
        editing = app.editing_activity
        activities_ok = (
            isinstance(acts, dict) and len(acts) >= 1
            and bool(catalog)
            and editing in acts
            and len(app.activity_tree.get_children()) == len(acts)
            and len(app.act_app_vars) == len(catalog)
            and app.var_act_title.get() == str((acts.get(editing) or {}).get("title") or editing)
            and app.btn_add_custom_program is not None
            and callable(getattr(app, "_open_add_program_dialog", None))
        )
    except Exception:  # noqa: BLE001
        activities_ok = False
    audio_ok = False
    try:
        mic_values = list(app.mic_combo.cget("values") or [])
        out_values = list(app.output_combo.cget("values") or [])
        audio_ok = (
            AUDIO_DEFAULT_LABEL in mic_values
            and AUDIO_DEFAULT_LABEL in out_values
            and str(app.var_mic_device.get()) in mic_values
            and str(app.var_output_device.get()) in out_values
            and AUDIO_DEFAULT_LABEL in app.audio_mic_map
            and AUDIO_DEFAULT_LABEL in app.audio_out_map
            and bool(str(app.audio_hint_label.cget("text")).strip())
            and "mic_device" in (app.data.get("settings") or {})
            and "output_device" in (app.data.get("settings") or {})
            and app.btn_check_mic is not None
        )
    except Exception:  # noqa: BLE001
        audio_ok = False
    combo_wheel_ok = False
    try:
        before_mic = str(app.var_mic_device.get())
        before_out = str(app.var_output_device.get())
        app.mic_combo.event_generate("<MouseWheel>", delta=-120)
        app.output_combo.event_generate("<MouseWheel>", delta=-120)
        root.update_idletasks()
        root.update()
        combo_wheel_ok = (
            str(app.var_mic_device.get()) == before_mic
            and str(app.var_output_device.get()) == before_out
        )
    except Exception:  # noqa: BLE001
        combo_wheel_ok = False
    all_ok = (
        theme_ok and combo_popdown_ok and parse_ok and button_ok
        and alias_add_ok and alias_dedup_ok and editor_ok
        and voice_list_ok and voice_select_ok and voice_helpers_ok
        and speech_gender_helpers_ok and gender_gui_ok
        and category_helpers_ok and category_gui_ok
        and volume_gui_ok and wake_hint_ok and autocheck_button_ok
        and activities_ok and audio_ok and combo_wheel_ok
    )
    user_voice_values = [value for value in voice_values if ":" in value]
    lines = [
        "SELF-TEST OK" if all_ok else "SELF-TEST FAILED",
        f"file={GAMES_FILE}",
        f"games={len(keys)}",
        f"first={keys[0] if keys else '-'}",
        f"widgets={widgets}",
        f"tabs={len(tabs)} ({'; '.join(tab_names)})",
        f"editor_ok={editor_ok}",
        f"hidden={len(app._ignored_keys())}",
        f"window={root.winfo_width()}x{root.winfo_height()}",
        f"theme={'dark' if theme_ok else 'broken'}",
        f"theme_ok={theme_ok}",
        f"theme_failed={','.join(failed_checks) if failed_checks else '-'}",
        f"titlebar_dark={bool(getattr(app, 'dark_titlebar', False))}",
        f"combo_popdown_ok={combo_popdown_ok}",
        f"parse_ok={parse_ok}",
        f"alias_button_ok={button_ok}",
        f"alias_add_ok={alias_add_ok}",
        f"alias_dedup_ok={alias_dedup_ok}",
        f"voices={len(voice_values)}",
        f"user_voices={','.join(user_voice_values) if user_voice_values else '-'}",
        f"voice_list_ok={voice_list_ok}",
        f"voice_select_ok={voice_select_ok}",
        f"voice_helpers_ok={voice_helpers_ok}",
        f"speech_gender_helpers_ok={speech_gender_helpers_ok}",
        f"speech_gender_gui_ok={gender_gui_ok}",
        f"categories={len(app.category_names)}",
        f"category_helpers_ok={category_helpers_ok}",
        f"category_gui_ok={category_gui_ok}",
        f"volume_gui_ok={volume_gui_ok}",
        f"wake_hint_ok={wake_hint_ok}",
        f"autocheck_button_ok={autocheck_button_ok}",
        f"activities_ok={activities_ok}",
        f"activities={len(app._activities_map())}",
        f"audio_ok={audio_ok}",
        f"combo_wheel_ok={combo_wheel_ok}",
        f"audio_mics={len(list(app.mic_combo.cget('values') or [])) - 1}",
        f"audio_outputs={len(list(app.output_combo.cget('values') or [])) - 1}",
    ]
    for line in lines:
        _stdout(line)
    app.close()
    return 0 if all_ok else 1


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    self_test = "--self-test" in argv
    if self_test:
        for stream in (sys.stdout, sys.stderr):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except Exception:  # noqa: BLE001
                pass
    if VG_IMPORT_ERROR is not None:
        _stdout(f"Не удалось импортировать voice_games.py: {VG_IMPORT_ERROR}")
        if not self_test:
            try:
                probe = tk.Tk()
                probe.withdraw()
                messagebox.showerror("Ошибка", f"Не удалось импортировать voice_games.py:\n{VG_IMPORT_ERROR}")
                probe.destroy()
            except Exception:  # noqa: BLE001
                pass
        return 1
    try:
        root = tk.Tk()
    except Exception as exc:  # noqa: BLE001
        _stdout(f"Не удалось создать окно: {exc}")
        return 1
    try:
        app = VoiceGamesApp(root, silent=self_test)
    except Exception as exc:  # noqa: BLE001
        _stdout(f"Ошибка запуска приложения: {exc}")
        if not self_test:
            try:
                messagebox.showerror("Ошибка запуска", f"Не удалось запустить приложение:\n{exc}", parent=root)
            except Exception:  # noqa: BLE001
                pass
        try:
            root.destroy()
        except Exception:  # noqa: BLE001
            pass
        return 1
    if self_test:
        try:
            return run_self_test(app)
        except Exception as exc:  # noqa: BLE001
            _stdout(f"SELF-TEST FAILED: {exc}")
            try:
                app.close()
            except Exception:  # noqa: BLE001
                pass
            return 1
    root.mainloop()
    return 0


if __name__ == "__main__":
    sys.exit(main())
