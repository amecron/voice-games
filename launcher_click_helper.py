# -*- coding: utf-8 -*-
"""Небольшой помощник для запуска гача-игр через штатный лаунчер.

Запускается с правами администратора (ShellExecute «runas»), ждёт окно
лаунчера (например, Silver Palace), поднимает его поверх окон, кликает
по кнопке «Начать игру» и проверяет, что игра действительно стартовала.
"""

import argparse
import ctypes
import sys
import time
from ctypes import wintypes
from datetime import datetime
from pathlib import Path

try:
    import psutil
except Exception:  # noqa: BLE001
    psutil = None

user32 = ctypes.windll.user32
kernel32 = ctypes.windll.kernel32

SW_HIDE = 0
SW_SHOW = 5
SW_RESTORE = 9
HWND_TOPMOST = -1
HWND_NOTOPMOST = -2
SWP_NOSIZE = 0x0001
SWP_NOMOVE = 0x0002
SWP_SHOWWINDOW = 0x0040
MOUSEEVENTF_LEFTDOWN = 0x0002
MOUSEEVENTF_LEFTUP = 0x0004

PRESETS = {
    "silver_palace": {
        "process": "SilverPalaceLauncherGlobal.exe",
        "title_re": r"silver\s*palace",
        "window_class_prefix": "Qt",
        "rel_x": 0.873,
        "rel_y": 0.803,
        "game_processes": ["SilverPalaceClient.exe", "SilverPalaceClient-Win64-Shipping.exe"],
        "exclude_processes": ["SilverPalaceLauncherGlobal.exe", "SilverPalaceMonitorGlobal.exe"],
        "launcher_wait_sec": 50.0,
        "game_wait_sec": 8.0,
        "click_attempts": 4,
    },
}


class RECT(ctypes.Structure):
    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                ("right", ctypes.c_long), ("bottom", ctypes.c_long)]


class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]


EnumWindowsProc = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
user32.EnumWindows.argtypes = [EnumWindowsProc, wintypes.LPARAM]
user32.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
user32.GetClassNameW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
user32.GetWindowRect.argtypes = [wintypes.HWND, ctypes.POINTER(RECT)]
user32.GetClientRect.argtypes = [wintypes.HWND, ctypes.POINTER(RECT)]
user32.ClientToScreen.argtypes = [wintypes.HWND, ctypes.POINTER(POINT)]
user32.IsWindowVisible.argtypes = [wintypes.HWND]
user32.IsIconic.argtypes = [wintypes.HWND]
user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
user32.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                ctypes.c_int, ctypes.c_int, ctypes.c_uint]
user32.BringWindowToTop.argtypes = [wintypes.HWND]
user32.SetForegroundWindow.argtypes = [wintypes.HWND]
user32.SetCursorPos.argtypes = [ctypes.c_int, ctypes.c_int]
user32.GetCursorPos.argtypes = [ctypes.POINTER(POINT)]
user32.mouse_event.argtypes = [wintypes.DWORD, wintypes.DWORD, wintypes.DWORD,
                               wintypes.DWORD, ctypes.c_void_p]


def _log(path, message):
    line = f"{datetime.now():%Y-%m-%d %H:%M:%S} {message}"
    try:
        if path:
            with open(path, "a", encoding="utf-8") as fh:
                fh.write(line + "\n")
    except OSError:
        pass
    try:
        sys.stderr.write(line + "\n")
        sys.stderr.flush()
    except Exception:  # noqa: BLE001
        pass


def _process_pids(names):
    names = {str(n).lower() for n in names if str(n).strip()}
    if not names or psutil is None:
        return set()
    pids = set()
    try:
        for proc in psutil.process_iter(["pid", "name"]):
            try:
                if (proc.info.get("name") or "").lower() in names:
                    pids.add(int(proc.info["pid"]))
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue
    except Exception:  # noqa: BLE001
        pass
    return pids


def _window_texts(hwnd):
    title = ctypes.create_unicode_buffer(512)
    cls = ctypes.create_unicode_buffer(256)
    try:
        user32.GetWindowTextW(hwnd, title, 512)
        user32.GetClassNameW(hwnd, cls, 256)
    except Exception:  # noqa: BLE001
        return "", ""
    return title.value or "", cls.value or ""


def _window_rect(hwnd):
    rect = RECT()
    try:
        if not user32.GetWindowRect(hwnd, ctypes.byref(rect)):
            return None
    except Exception:  # noqa: BLE001
        return None
    return rect


def _find_launcher_window(pids, preset):
    import re
    title_re = re.compile(preset.get("title_re") or r".+", re.I)
    class_prefix = str(preset.get("window_class_prefix") or "")
    best = None
    best_area = -1

    def callback(hwnd, _lparam):
        nonlocal best, best_area
        try:
            pid = wintypes.DWORD()
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            if int(pid.value) not in pids:
                return True
            title, cls = _window_texts(hwnd)
            if not title_re.search(title):
                return True
            if class_prefix and not cls.startswith(class_prefix):
                return True
            if title.lower() in ("default ime", "msctfime ui"):
                return True
            rect = _window_rect(hwnd)
            area = 0
            if rect is not None:
                w = max(0, rect.right - rect.left)
                h = max(0, rect.bottom - rect.top)
                area = w * h
            if area > best_area or (best is None and area == 0):
                best = hwnd
                best_area = area
        except Exception:  # noqa: BLE001
            pass
        return True

    try:
        user32.EnumWindows(EnumWindowsProc(callback), 0)
    except Exception:  # noqa: BLE001
        pass
    return best, best_area


def _client_geometry(hwnd):
    rect = RECT()
    try:
        user32.GetClientRect(hwnd, ctypes.byref(rect))
    except Exception:  # noqa: BLE001
        rect = RECT()
    w = int(rect.right - rect.left)
    h = int(rect.bottom - rect.top)
    if w >= 200 and h >= 150:
        origin = POINT()
        origin.x = 0
        origin.y = 0
        if user32.ClientToScreen(hwnd, ctypes.byref(origin)):
            return origin.x, origin.y, w, h
    wrect = _window_rect(hwnd)
    if wrect is None:
        return None
    return wrect.left, wrect.top, int(wrect.right - wrect.left), int(wrect.bottom - wrect.top)


def _prepare_and_click(hwnd, rel_x, rel_y):
    try:
        if user32.IsIconic(hwnd):
            user32.ShowWindow(hwnd, SW_RESTORE)
        user32.ShowWindow(hwnd, SW_SHOW)
        user32.SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                            SWP_NOMOVE | SWP_NOSIZE | SWP_SHOWWINDOW)
        user32.BringWindowToTop(hwnd)
        user32.SetForegroundWindow(hwnd)
    except Exception:  # noqa: BLE001
        pass
    time.sleep(0.7)
    geom = _client_geometry(hwnd)
    if not geom:
        return None
    left, top, width, height = geom
    if width < 400 or height < 300:
        return None
    click_x = left + int(width * rel_x)
    click_y = top + int(height * rel_y)
    old = POINT()
    has_old = bool(user32.GetCursorPos(ctypes.byref(old)))
    try:
        user32.SetCursorPos(click_x, click_y)
        time.sleep(0.18)
        user32.mouse_event(MOUSEEVENTF_LEFTDOWN, 0, 0, 0, None)
        time.sleep(0.09)
        user32.mouse_event(MOUSEEVENTF_LEFTUP, 0, 0, 0, None)
        time.sleep(0.12)
        if has_old:
            user32.SetCursorPos(old.x, old.y)
    except Exception:  # noqa: BLE001
        pass
    return click_x, click_y, width, height


def _game_started(preset):
    names = set(preset.get("game_processes") or [])
    excludes = {n.lower() for n in (preset.get("exclude_processes") or [])}
    for name in names:
        if name.lower() in excludes:
            continue
        if _process_pids([name]):
            return True
    return False


def run(preset_name, log_path):
    preset = PRESETS.get(preset_name)
    if not preset:
        _log(log_path, f"неизвестный пресет: {preset_name!r}")
        return 2
    try:
        elevated = bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:  # noqa: BLE001
        elevated = False
    _log(log_path, f"старт preset={preset_name} elevated={elevated} pid={Path(sys.executable).name}")
    if _game_started(preset):
        _log(log_path, "игра уже запущена — нажимать не нужно")
        return 0
    wait_launcher = float(preset.get("launcher_wait_sec", 45.0))
    game_wait = float(preset.get("game_wait_sec", 8.0))
    attempts = max(1, int(preset.get("click_attempts", 3)))
    rel_x = float(preset.get("rel_x", 0.873))
    rel_y = float(preset.get("rel_y", 0.803))

    deadline = time.time() + wait_launcher
    hwnd = None
    last_pids = None
    while time.time() < deadline:
        if _game_started(preset):
            _log(log_path, "игра запустилась сама (кнопка не понадобилась)")
            return 0
        pids = _process_pids([preset["process"]])
        if pids:
            last_pids = pids
            hwnd, area = _find_launcher_window(pids, preset)
            if hwnd:
                geom = _client_geometry(hwnd)
                if geom and geom[2] >= 500 and geom[3] >= 350:
                    log_rect = _window_rect(hwnd)
                    if log_rect is not None:
                        try:
                            user32.ShowWindow(hwnd, SW_SHOW)
                        except Exception:  # noqa: BLE001
                            pass
                    break
                # окно могло быть свёрнуто в трей — пробуем показать
                try:
                    user32.ShowWindow(hwnd, SW_RESTORE)
                except Exception:  # noqa: BLE001
                    pass
        time.sleep(0.5)

    if not hwnd:
        _log(log_path, f"окно лаунчера не найдено за {wait_launcher:.0f} с (pid лаунчера: {sorted(last_pids or [])})")
        return 1

    # Даём окну дорисоваться после показа/восстановления
    time.sleep(1.2)
    for attempt in range(1, attempts + 1):
        if _game_started(preset):
            _log(log_path, "игра запустилась")
            return 0
        # окно могло пересоздаться — обновляем дескриптор
        pids = _process_pids([preset["process"]])
        if pids:
            new_hwnd, _area = _find_launcher_window(pids, preset)
            if new_hwnd:
                hwnd = new_hwnd
        clicked = _prepare_and_click(hwnd, rel_x, rel_y)
        if not clicked:
            _log(log_path, f"попытка {attempt}: окно ещё не готово")
            time.sleep(1.0)
            continue
        cx, cy, w, h = clicked
        _log(log_path, f"попытка {attempt}: клик {cx},{cy} (окно {w}x{h})")
        end = time.time() + game_wait
        while time.time() < end:
            if _game_started(preset):
                _log(log_path, "игра запустилась после нажатия «Начать игру»")
                return 0
            time.sleep(0.25)
        # если лаунчер уже закрылся, возможно игра стартует с задержкой
        if not _process_pids([preset["process"]]):
            time.sleep(1.5)
            if _game_started(preset):
                _log(log_path, "игра запустилась, лаунчер закрылся")
                return 0
    try:
        user32.SetWindowPos(hwnd, HWND_NOTOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE)
    except Exception:  # noqa: BLE001
        pass
    _log(log_path, "не удалось запустить игру: кнопка не сработала")
    return 1


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--preset", default="silver_palace")
    parser.add_argument("--log", default="")
    args = parser.parse_args(argv)
    try:
        return run(args.preset, args.log)
    except Exception as exc:  # noqa: BLE001
        _log(args.log, f"ошибка помощника: {exc!r}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
