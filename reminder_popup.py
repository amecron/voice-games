# -*- coding: utf-8 -*-
"""Всплывающее окно напоминания в правом верхнем углу экрана.

Запускается из voice_games.py: python reminder_popup.py --text "Вам надо выпить таблетку."
Окно без рамки, поверх всех окон, в правом верхнем углу активного монитора (где курсор);
размер и шрифты масштабируются под разрешение и DPI монитора (эталон — 1920x1080).
Закрывается кликом или само через --duration секунд (по умолчанию 30).
"""

import argparse
import ctypes
import json
import os
import sys
import tempfile
import time
from datetime import datetime
from pathlib import Path

import tkinter as tk
import tkinter.font as tkfont

CARD_BG = "#14171c"
BORDER = "#343b47"
TEXT = "#f2f5f9"
TEXT_FAINT = "#69737f"
ACCENT = "#d29922"
ACCENT_BRIGHT = "#f0b429"
FONT_FAMILY = "Segoe UI"

BASE_SCREEN_W = 1920.0
BASE_SCREEN_H = 1080.0
MIN_SCALE = 0.5
MAX_SCALE = 1.6
BASE_WINDOW_WIDTH = 384.0
BASE_MARGIN = 24.0
BASE_STACK_GAP = 10.0
BASE_PADDING = 16.0
BASE_ACCENT_WIDTH = 6.0
BASE_BAR_HEIGHT = 3.0
BASE_TITLE_PX = 12.0
BASE_MESSAGE_PX = 19.0
BASE_HINT_PX = 11.0
MIN_WINDOW_WIDTH = 240
MAX_WIDTH_FRACTION = 0.42
DEFAULT_DURATION = 30.0

STACK_FILE = Path(tempfile.gettempdir()) / "voice_games_popups.json"

MONITOR_DEFAULTTONULL = 0
MONITOR_DEFAULTTOPRIMARY = 1
MONITOR_DEFAULTTONEAREST = 2


class _POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]


class _RECT(ctypes.Structure):
    _fields_ = [
        ("left", ctypes.c_long), ("top", ctypes.c_long),
        ("right", ctypes.c_long), ("bottom", ctypes.c_long),
    ]


class _MONITORINFO(ctypes.Structure):
    _fields_ = [
        ("cbSize", ctypes.c_ulong),
        ("rcMonitor", _RECT),
        ("rcWork", _RECT),
        ("dwFlags", ctypes.c_ulong),
    ]


def _enable_dpi_awareness():
    if os.name != "nt":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


def _windows_monitor_info():
    if os.name != "nt":
        return None
    try:
        user32 = ctypes.windll.user32
        user32.GetCursorPos.argtypes = [ctypes.POINTER(_POINT)]
        user32.GetCursorPos.restype = ctypes.c_int
        user32.MonitorFromPoint.argtypes = [_POINT, ctypes.c_ulong]
        user32.MonitorFromPoint.restype = ctypes.c_void_p
        user32.GetMonitorInfoW.argtypes = [ctypes.c_void_p, ctypes.POINTER(_MONITORINFO)]
        user32.GetMonitorInfoW.restype = ctypes.c_int
    except Exception:
        return None
    hmon = None
    try:
        point = _POINT()
        if user32.GetCursorPos(ctypes.byref(point)):
            hmon = user32.MonitorFromPoint(point, MONITOR_DEFAULTTONEAREST)
        if not hmon:
            hmon = user32.MonitorFromPoint(_POINT(0, 0), MONITOR_DEFAULTTOPRIMARY)
        if not hmon:
            return None
        info = _MONITORINFO()
        info.cbSize = ctypes.sizeof(_MONITORINFO)
        if not user32.GetMonitorInfoW(hmon, ctypes.byref(info)):
            return None
        mon = info.rcMonitor
        work = info.rcWork
        return {
            "mon_left": int(mon.left), "mon_top": int(mon.top),
            "mon_right": int(mon.right), "mon_bottom": int(mon.bottom),
            "left": int(work.left), "top": int(work.top),
            "right": int(work.right), "bottom": int(work.bottom),
        }
    except Exception:
        return None


def _fallback_monitor(root):
    if root is not None:
        try:
            sw = int(root.winfo_screenwidth())
            sh = int(root.winfo_screenheight())
        except tk.TclError:
            sw, sh = 1920, 1080
    else:
        sw, sh = 1920, 1080
    return {
        "left": 0, "top": 0, "right": sw, "bottom": sh,
        "mon_w": sw, "mon_h": sh, "key": f"0,0,{sw},{sh}",
    }


def get_active_monitor(root=None):
    if os.name == "nt":
        win = _windows_monitor_info()
        if win:
            mon_w = win["mon_right"] - win["mon_left"]
            mon_h = win["mon_bottom"] - win["mon_top"]
            if mon_w > 0 and mon_h > 0:
                return {
                    "left": win["left"], "top": win["top"],
                    "right": win["right"], "bottom": win["bottom"],
                    "mon_w": mon_w, "mon_h": mon_h,
                    "key": f"{win['mon_left']},{win['mon_top']},{win['mon_right']},{win['mon_bottom']}",
                }
    return _fallback_monitor(root)


def parse_screen_override(value):
    text = str(value or "").strip().lower().replace("х", "x")
    if not text:
        return None
    origin_x = 0
    origin_y = 0
    if "@" in text:
        text, _, origin = text.partition("@")
        try:
            ox, oy = origin.split(",")
            origin_x, origin_y = int(ox), int(oy)
        except ValueError:
            return None
    if "x" not in text:
        return None
    try:
        w_raw, h_raw = text.split("x", 1)
        w, h = int(w_raw), int(h_raw)
    except ValueError:
        return None
    if w <= 0 or h <= 0:
        return None
    return {
        "left": origin_x, "top": origin_y, "right": origin_x + w, "bottom": origin_y + h,
        "mon_w": w, "mon_h": h,
        "key": f"{origin_x},{origin_y},{origin_x + w},{origin_y + h}",
    }


def compute_scale(screen_w, screen_h):
    sw = max(1.0, float(screen_w))
    sh = max(1.0, float(screen_h))
    scale = min(sw / BASE_SCREEN_W, sh / BASE_SCREEN_H)
    return max(MIN_SCALE, min(MAX_SCALE, scale))


def compute_layout(screen_w, screen_h):
    sw = max(MIN_WINDOW_WIDTH, int(screen_w))
    sh = max(200, int(screen_h))
    scale = compute_scale(sw, sh)

    def scaled(base, minimum):
        return max(int(minimum), int(round(base * scale)))

    width = int(round(BASE_WINDOW_WIDTH * scale))
    width = max(MIN_WINDOW_WIDTH, min(width, int(sw * MAX_WIDTH_FRACTION)))
    margin = scaled(BASE_MARGIN, 10)
    margin = min(margin, max(8, int(sw * 0.04)))
    gap = scaled(BASE_STACK_GAP, 6)
    padding = scaled(BASE_PADDING, 10)
    accent_w = scaled(BASE_ACCENT_WIDTH, 4)
    bar_h = scaled(BASE_BAR_HEIGHT, 2)
    title_px = scaled(BASE_TITLE_PX, 10)
    msg_px = scaled(BASE_MESSAGE_PX, 13)
    hint_px = scaled(BASE_HINT_PX, 9)
    wrap = max(120, width - 2 - accent_w - 2 * padding - int(round(10 * scale)))
    return {
        "scale": scale,
        "width": width,
        "margin": margin,
        "gap": gap,
        "padding": padding,
        "accent_w": accent_w,
        "bar_h": bar_h,
        "title_px": title_px,
        "time_px": title_px,
        "msg_px": msg_px,
        "hint_px": hint_px,
        "wrap": wrap,
    }


def place_popup(width, height, monitor, offset=0, margin=24):
    left = int(monitor["left"])
    top = int(monitor["top"])
    right = int(monitor["right"])
    bottom = int(monitor["bottom"])
    x = right - int(width) - int(margin)
    if x < left:
        x = left
    y = top + int(margin) + max(0, int(offset))
    max_y = bottom - int(height) - int(margin)
    if y > max_y:
        y = max(top, max_y)
    return int(x), int(y)


def _pid_alive(pid):
    try:
        pid = int(pid)
    except (TypeError, ValueError):
        return False
    if pid <= 0:
        return False
    if os.name == "nt":
        process_query_limited_information = 0x1000
        still_active = 259
        handle = ctypes.windll.kernel32.OpenProcess(
            process_query_limited_information, False, pid,
        )
        if not handle:
            return False
        try:
            code = ctypes.c_ulong()
            ok = ctypes.windll.kernel32.GetExitCodeProcess(handle, ctypes.byref(code))
            return bool(ok) and code.value == still_active
        finally:
            ctypes.windll.kernel32.CloseHandle(handle)
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def _load_stack():
    try:
        raw = json.loads(STACK_FILE.read_text(encoding="utf-8"))
    except Exception:
        return []
    entries = []
    if isinstance(raw, list):
        for item in raw:
            if not isinstance(item, dict):
                continue
            pid = item.get("pid")
            if not pid or not _pid_alive(pid):
                continue
            try:
                entries.append({
                    "pid": int(pid), "h": int(item.get("h") or 0),
                    "mon": str(item.get("mon") or ""),
                })
            except (TypeError, ValueError):
                continue
    return entries


def _save_stack(entries):
    try:
        STACK_FILE.write_text(json.dumps(entries, ensure_ascii=False), encoding="utf-8")
    except OSError:
        pass


def _pick_font(root, candidates, default=("Segoe UI", 10)):
    try:
        families = set(tkfont.families(root))
    except tk.TclError:
        families = set()
    for family in candidates:
        if family in families:
            return family
    return default[0]


def _build_window(text, duration, debug=False, screen_override=None):
    root = tk.Tk()
    root.withdraw()
    root.title("Напоминание")
    root.overrideredirect(True)
    root.configure(bg=BORDER)

    monitor = screen_override or get_active_monitor(root)
    layout = compute_layout(monitor["mon_w"], monitor["mon_h"])
    family = _pick_font(root, [FONT_FAMILY, "Segoe UI Variable", "Tahoma", "Arial"])

    font_title = tkfont.Font(family=family, size=-layout["title_px"], weight="bold")
    font_time = tkfont.Font(family=family, size=-layout["time_px"])
    font_msg = tkfont.Font(family=family, size=-layout["msg_px"], weight="bold")
    font_hint = tkfont.Font(family=family, size=-layout["hint_px"])

    card = tk.Frame(root, bg=CARD_BG)
    card.pack(fill="both", expand=True, padx=1, pady=1)

    accent = tk.Frame(card, bg=ACCENT, width=layout["accent_w"])
    accent.pack(side="left", fill="y")
    accent.pack_propagate(False)

    padding = layout["padding"]
    body = tk.Frame(card, bg=CARD_BG, padx=padding, pady=max(4, padding - 3))
    body.pack(side="left", fill="both", expand=True)

    header = tk.Frame(body, bg=CARD_BG)
    header.pack(fill="x")
    title_lbl = tk.Label(
        header, text="НАПОМИНАНИЕ", bg=CARD_BG, fg=ACCENT_BRIGHT,
        font=font_title, anchor="w",
    )
    title_lbl.pack(side="left")
    time_lbl = tk.Label(
        header, text=datetime.now().strftime("%H:%M"), bg=CARD_BG, fg=TEXT_FAINT,
        font=font_time, anchor="e",
    )
    time_lbl.pack(side="right")

    msg_lbl = tk.Label(
        body, text=text, bg=CARD_BG, fg=TEXT, font=font_msg,
        wraplength=layout["wrap"], justify="left", anchor="w",
    )
    msg_lbl.pack(fill="x", pady=(max(6, round(9 * layout["scale"])), max(8, round(12 * layout["scale"]))))

    hint_lbl = tk.Label(
        body, text="Нажмите, чтобы закрыть", bg=CARD_BG, fg=TEXT_FAINT,
        font=font_hint, anchor="w",
    )
    hint_lbl.pack(fill="x")

    bar_height = layout["bar_h"]
    progress = tk.Frame(root, bg=ACCENT, height=bar_height)
    progress.place(relx=0.0, rely=1.0, anchor="sw", relwidth=1.0, height=bar_height)

    widgets = (root, card, accent, body, header, title_lbl, time_lbl, msg_lbl, hint_lbl)

    root.update_idletasks()
    width = layout["width"]
    height = max(1, root.winfo_reqheight())

    entries = [e for e in _load_stack() if e["pid"] != os.getpid()]
    offset = sum(
        max(0, e["h"]) + layout["gap"]
        for e in entries if e.get("mon") == monitor["key"]
    )
    x, y = place_popup(width, height, monitor, offset=offset, margin=layout["margin"])

    root.geometry(f"{width}x{height}{x:+d}{y:+d}")
    entries.append({"pid": os.getpid(), "h": height, "mon": monitor["key"]})
    _save_stack(entries)

    closed = {"flag": False}

    def close(_event=None):
        if closed["flag"]:
            return
        closed["flag"] = True
        try:
            _save_stack([e for e in _load_stack() if e["pid"] != os.getpid()])
        except Exception:
            pass
        try:
            root.destroy()
        except tk.TclError:
            pass

    for widget in widgets:
        widget.bind("<Button-1>", close)
    root.bind("<Escape>", close)
    root.protocol("WM_DELETE_WINDOW", close)

    root.deiconify()
    root.attributes("-topmost", True)
    root.lift()

    if debug:
        print(
            f"POPUP_GEOMETRY x={x} y={y} w={width} h={height} "
            f"screen={monitor['mon_w']}x{monitor['mon_h']} "
            f"work={monitor['left']},{monitor['top']},{monitor['right']},{monitor['bottom']} "
            f"scale={layout['scale']:.3f} margin={layout['margin']} "
            f"msg_px={layout['msg_px']} pid={os.getpid()}",
            flush=True,
        )

    started = time.monotonic()
    duration = max(0.5, float(duration))

    def tick():
        if closed["flag"]:
            return
        elapsed = time.monotonic() - started
        remaining = duration - elapsed
        if remaining <= 0:
            close()
            return
        try:
            progress.place_configure(relwidth=max(0.0, min(1.0, remaining / duration)))
        except tk.TclError:
            return
        root.after(100, tick)

    root.after(100, tick)
    return root, close


def main(argv=None):
    parser = argparse.ArgumentParser(description="Всплывающее окно напоминания")
    parser.add_argument("--text", required=True)
    parser.add_argument("--duration", type=float, default=DEFAULT_DURATION)
    parser.add_argument("--debug", action="store_true")
    parser.add_argument("--screen", default="", help="Проверка: WxH или WxH@x,y")
    args = parser.parse_args(argv)
    text = str(args.text or "").strip()
    if not text:
        return 0
    override = parse_screen_override(args.screen)
    _enable_dpi_awareness()
    root, _close = _build_window(text, args.duration, debug=args.debug, screen_override=override)
    root.mainloop()
    return 0


if __name__ == "__main__":
    sys.exit(main())
