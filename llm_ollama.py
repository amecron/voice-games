# -*- coding: utf-8 -*-
"""Локальный разбор голосовых команд через Ollama (только стандартная библиотека).

Модуль даёт два инструмента:
  * ensure_server() — поднять портативный `ollama serve`, если сервер ещё не запущен;
  * OllamaLLM.interpret() — превратить свободную фразу («слушай, давай рубанём
    в контру») в словарь {"intent": ..., "game": ...} с точным названием игры
    из переданного списка.

Пример использования из voice_games.py:

    import llm_ollama

    llm_ollama.ensure_server(BASE_DIR, log=log)
    llm = llm_ollama.OllamaLLM(log=log)
    if llm.available():
        result = llm.interpret(text, titles, running_titles, hints)
        # result: {"intent": "launch", "game": "Counter-Strike 2"} или None при сбое
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
import urllib.error
import urllib.request
from pathlib import Path

DEFAULT_BASE_URL = "http://127.0.0.1:11434"
DEFAULT_MODEL = "qwen3:4b-instruct-2507-q4_K_M"

IS_WINDOWS = os.name == "nt"
CREATE_NO_WINDOW = 0x08000000
DETACHED_PROCESS = 0x00000008

ALLOWED_INTENTS = (
    "launch",
    "close",
    "close_all",
    "list",
    "running",
    "history",
    "categories",
    "recommend",
    "help",
    "rescan",
    "repeat",
    "exit",
    "none",
)

GAME_INTENTS = ("launch", "close")

INTENTS_TEXT = (
    "launch — запустить игру («запусти контру», «слушай, давай рубанём в холлоу найт», "
    "«вруби валорант», «поиграем в майнкрафт»);\n"
    "close — закрыть игру («закрой нафиг эту игру», «выруби валорант», «заверши игру»);\n"
    "close_all — закрыть все игры («закрой все игры», «выключи все игры»);\n"
    "list — показать список игр («какие игры у меня есть», «список игр»);\n"
    "running — что сейчас запущено («что сейчас запущено», «какие игры сейчас открыты»);\n"
    "history — история запусков («во что я играл вчера», «история игр»);\n"
    "categories — предложить категории игр или помочь выбрать, во что поиграть "
    "(«предложи категории», «во что мне сегодня поиграть», «не знаю, во что поиграть»);\n"
    "recommend — подобрать пару игр из названной категории («давай в рогалики», "
    "«хочу поиграть в гачи», «предложи игры из категории сюжетные»);\n"
    "help — помощь («что ты умеешь», «помощь»);\n"
    "rescan — обновить список игр («обнови список игр», «пересканируй игры»);\n"
    "repeat — повторить последнюю команду («повтори»);\n"
    "exit — выйти из ассистента («выключись», «закройся», «выход»);\n"
    "none — не команда: болтовня, вопрос не по теме, непонятная фраза "
    "(«сколько будет два плюс два»)."
)

RULES_TEXT = (
    "Правила:\n"
    "1. Ответ — JSON {\"intent\": строка, \"game\": строка или null, \"category\": строка или null}. "
    "game — ТОЛЬКО точное название из списка игр ниже (символ в символ) для launch и close, "
    "для всех остальных intent game всегда null. category — ТОЛЬКО точное название из списка "
    "категорий для recommend, для всех остальных intent category всегда null.\n"
    "2. Разговорные названия, сленг, искажения и ошибки распознавания сопоставляй "
    "с подходящей игрой из списка: «контра», «кс», «контру» → Counter-Strike 2; "
    "«вало», «валорант» → VALORANT; «холлоу найт» → Hollow Knight; «фортнайт» → Fortnite.\n"
    "3. launch: если игра не названа или её нет в списке — game: null. Если пользователь явно "
    "просит запустить конкретную игру, которой нет в списке (например, «запусти доту»), верни "
    "intent launch с game: null. Никогда не выдумывай игру, которой нет в списке.\n"
    "4. close: если игра не названа, непонятна или сказано «эта игра» — смотри на список "
    "запущенных игр: запущена ровно одна игра → game = она; запущено две или больше → game: null "
    "(не угадывай первую из списка); ничего не запущено → game: null.\n"
    "5. recommend: пользователь называет категорию или просит подобрать игры из категории "
    "(«давай в рогалики», «хочу сюжетные», «предложи игры из категории гачи») → category = "
    "подходящая категория из списка категорий, game: null. Если категория не названа или её "
    "нет в списке — верни intent categories, category: null.\n"
    "6. categories: общее желание поиграть без категории или просьба предложить категории "
    "(«во что мне сегодня поиграть», «предложи категории», «погамать бы во что-нибудь») → "
    "intent categories, game: null, category: null.\n"
    "7. Если в фразе нет просьбы запустить или закрыть конкретную игру, а лишь болтовня или "
    "вопрос не по теме — intent: none, game: null, category: null.\n"
    "8. Список игр ниже — все игры пользователя; возвращай название из списка, даже если игра "
    "сейчас не запущена."
)

EXAMPLES_TEXT = (
    "Примеры:\n"
    "«запусти контру» → {\"intent\":\"launch\",\"game\":\"Counter-Strike 2\",\"category\":null}\n"
    "«слушай, давай рубанём в холлоу найт» → {\"intent\":\"launch\",\"game\":\"Hollow Knight\",\"category\":null}\n"
    "«вруби валорант» → {\"intent\":\"launch\",\"game\":\"VALORANT\",\"category\":null}\n"
    "«запусти фортнайт» → {\"intent\":\"launch\",\"game\":\"Fortnite\",\"category\":null}\n"
    "«запусти доту» → {\"intent\":\"launch\",\"game\":null,\"category\":null}\n"
    "«закрой нафиг эту игру» (запущено: VALORANT) → {\"intent\":\"close\",\"game\":\"VALORANT\",\"category\":null}\n"
    "«закрой эту игру» (запущено: VALORANT, Counter-Strike 2) → {\"intent\":\"close\",\"game\":null,\"category\":null}\n"
    "«закрой все игры» → {\"intent\":\"close_all\",\"game\":null,\"category\":null}\n"
    "«во что я играл вчера» → {\"intent\":\"history\",\"game\":null,\"category\":null}\n"
    "«какие игры у меня есть» → {\"intent\":\"list\",\"game\":null,\"category\":null}\n"
    "«что сейчас запущено» → {\"intent\":\"running\",\"game\":null,\"category\":null}\n"
    "«во что мне сегодня поиграть» → {\"intent\":\"categories\",\"game\":null,\"category\":null}\n"
    "«предложи мне какие-нибудь категории» → {\"intent\":\"categories\",\"game\":null,\"category\":null}\n"
    "«давай в рогалики» → {\"intent\":\"recommend\",\"game\":null,\"category\":\"рогалики\"}\n"
    "«хочу поиграть в гачи» → {\"intent\":\"recommend\",\"game\":null,\"category\":\"гачи\"}\n"
    "«предложи игру из категории сюжетные» → {\"intent\":\"recommend\",\"game\":null,\"category\":\"сюжетные\"}\n"
    "«погамать бы во что-нибудь» → {\"intent\":\"categories\",\"game\":null,\"category\":null}\n"
    "«сколько будет два плюс два» → {\"intent\":\"none\",\"game\":null,\"category\":null}"
)


# ---------------------------------------------------------------------------
# Служебные функции
# ---------------------------------------------------------------------------


def _emit(log, message: str) -> None:
    """Пишет сообщение в переданный лог (функция, logging-объект или файл)."""
    if log is None:
        return
    try:
        if callable(log):
            log(message)
        elif hasattr(log, "info"):
            log.info(message)
        elif hasattr(log, "write"):
            log.write(message + "\n")
    except Exception:
        pass


def _normalize(value) -> str:
    text = str(value or "").strip().lower().replace("ё", "е")
    return re.sub(r"\s+", " ", text)


def _make_opener():
    # Локальный сервер: отключаем системные/окруженческие прокси, иначе 127.0.0.1
    # может уйти в прокси и запрос повиснет.
    return urllib.request.build_opener(urllib.request.ProxyHandler({}))


def _get_json(opener, url: str, timeout: float):
    with opener.open(url, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", "replace")
    return json.loads(raw)


def _tags_alive(opener, base_url: str, timeout: float = 2.0) -> bool:
    try:
        data = _get_json(opener, base_url.rstrip("/") + "/api/tags", timeout)
    except Exception:
        return False
    return isinstance(data, dict) and isinstance(data.get("models"), list)


def _model_names(tags: dict) -> list[str]:
    names = []
    for item in (tags or {}).get("models") or []:
        if isinstance(item, dict):
            name = item.get("name") or item.get("model")
            if name:
                names.append(str(name))
    return names


def _model_matches(name: str, wanted: str) -> bool:
    name_l = str(name or "").strip().lower()
    wanted_l = str(wanted or "").strip().lower()
    if not name_l or not wanted_l:
        return False
    if name_l == wanted_l:
        return True
    if ":" not in wanted_l and name_l == wanted_l + ":latest":
        return True
    if ":" not in name_l and wanted_l == name_l + ":latest":
        return True
    return False


def _find_ollama_exe(project: Path) -> Path | None:
    candidates = [
        project / "tools" / "ollama" / "ollama.exe",
        project / "tools" / "ollama" / "bin" / "ollama.exe",
    ]
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    found = shutil.which("ollama")
    if found:
        return Path(found)
    return None


def is_server_running(base_url: str = DEFAULT_BASE_URL, timeout: float = 1.5) -> bool:
    """Проверяет, отвечает ли уже запущенный сервер Ollama (без автозапуска)."""
    return _tags_alive(_make_opener(), (base_url or DEFAULT_BASE_URL).rstrip("/"), timeout)


def ensure_server(project_dir=None, base_url: str = DEFAULT_BASE_URL, log=None, wait_sec: float = 25) -> bool:
    """Убеждается, что сервер Ollama отвечает на /api/tags.

    Если сервер уже жив — True. Иначе запускает `ollama.exe serve` в фоне
    (cwd = папка exe, OLLAMA_MODELS=<project_dir>/models/ollama, без окна),
    ждёт до wait_sec появления /api/tags и возвращает True/False.
    Запущенный сервер не останавливается.
    """
    base_url = (base_url or DEFAULT_BASE_URL).rstrip("/")
    opener = _make_opener()
    if _tags_alive(opener, base_url, timeout=2.0):
        return True

    project = Path(project_dir).resolve() if project_dir else Path(__file__).resolve().parent
    exe = _find_ollama_exe(project)
    if exe is None:
        _emit(log, f"LLM: ollama.exe не найден (искал в {project / 'tools' / 'ollama'} и PATH)")
        return False

    env = os.environ.copy()
    env["OLLAMA_MODELS"] = str(project / "models" / "ollama")
    host = base_url.split("://", 1)[-1].split("/", 1)[0]
    env["OLLAMA_HOST"] = host or "127.0.0.1:11434"

    creationflags = 0
    if IS_WINDOWS:
        creationflags = CREATE_NO_WINDOW | DETACHED_PROCESS

    try:
        subprocess.Popen(
            [str(exe), "serve"],
            cwd=str(exe.parent),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            creationflags=creationflags,
            close_fds=True,
        )
    except Exception as exc:
        _emit(log, f"LLM: не удалось запустить {exe}: {exc}")
        return False

    deadline = time.monotonic() + max(0.0, float(wait_sec))
    while time.monotonic() < deadline:
        time.sleep(0.4)
        if _tags_alive(opener, base_url, timeout=1.5):
            _emit(log, f"LLM: сервер Ollama запущен ({exe})")
            return True

    _emit(log, f"LLM: сервер Ollama не ответил за {wait_sec:g} с")
    return False


def _extract_json_object(raw) -> dict | None:
    """Достаёт первый JSON-объект из ответа модели (снимает ```json обёртки)."""
    if not isinstance(raw, str):
        return None
    text = raw.strip()
    if not text:
        return None
    text = re.sub(r"^```(?:json)?\s*", "", text, flags=re.IGNORECASE)
    text = re.sub(r"\s*```$", "", text)
    try:
        obj = json.loads(text)
        if isinstance(obj, dict):
            return obj
    except Exception:
        pass
    start = text.find("{")
    if start == -1:
        return None
    depth = 0
    in_string = False
    escaped = False
    for pos in range(start, len(text)):
        ch = text[pos]
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            continue
        if ch == '"':
            in_string = True
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                try:
                    obj = json.loads(text[start : pos + 1])
                except Exception:
                    return None
                return obj if isinstance(obj, dict) else None
    return None


# ---------------------------------------------------------------------------
# Класс для разбора команд
# ---------------------------------------------------------------------------


class OllamaLLM:
    """Разбор свободных голосовых фраз в {"intent", "game"} через /api/chat Ollama."""

    def __init__(
        self,
        base_url: str = DEFAULT_BASE_URL,
        model: str = DEFAULT_MODEL,
        timeout: float = 20.0,
        keep_alive="10m",
        log=None,
        num_ctx: int = 4096,
    ):
        self.base_url = (base_url or DEFAULT_BASE_URL).rstrip("/")
        self.model = model
        self.timeout = float(timeout)
        self.keep_alive = keep_alive
        self.log = log
        self.num_ctx = int(num_ctx)
        self.installed_titles: list[str] | None = None
        self._opener = _make_opener()
        # Qwen3 в Ollama умеет «размышлять»; для разборщика команд это лишнее
        # и долгое, поэтому для моделей семейства qwen3 шлём "think": false.
        base = str(model or "").split(":", 1)[0].strip().lower()
        self._send_think = base.startswith("qwen3")

    # -- доступность --------------------------------------------------------

    def available(self) -> bool:
        """Быстро проверяет: сервер отвечает и нужная модель загружена (есть в /api/tags)."""
        try:
            tags = _get_json(self._opener, self.base_url + "/api/tags", timeout=2.0)
        except Exception:
            return False
        return any(_model_matches(name, self.model) for name in _model_names(tags))

    # -- промпт -------------------------------------------------------------

    def _build_system_prompt(
        self, titles: list[str], running: list[str], hints: dict, categories: list[str] | None = None
    ) -> str:
        parts = [
            "Ты — разборщик голосовых команд для игрового ассистента на ПК. "
            "Пользователь говорит по-русски, разговорно, иногда с ошибками распознавания речи. "
            "Отвечай ТОЛЬКО JSON-объектом {\"intent\": \"...\", \"game\": ..., \"category\": ...} "
            "без пояснений.",
            "Допустимые intent:\n" + INTENTS_TEXT,
            RULES_TEXT,
            EXAMPLES_TEXT,
            "Игры: " + ", ".join(titles),
        ]
        if categories:
            parts.append("Категории игр: " + ", ".join(str(c) for c in categories if str(c).strip()))
        if hints:
            pairs = []
            for title, aliases in hints.items():
                if not aliases:
                    continue
                if isinstance(aliases, str):
                    aliases = [aliases]
                clean = [str(a).strip() for a in aliases if str(a).strip()]
                if clean:
                    pairs.append(f"{title}: {', '.join(clean)}")
            if pairs:
                parts.append("Подсказки (как говорят → название): " + "; ".join(pairs))
        parts.append("Сейчас запущено: " + (", ".join(running) if running else "ничего"))
        return "\n\n".join(parts)

    # -- сопоставление игры ------------------------------------------------

    @staticmethod
    def _match_game(value, titles: list[str], hints: dict) -> str | None:
        if not isinstance(value, str):
            return None
        key = _normalize(value).strip(" \t\"'«»")
        if not key or key in ("null", "none", "нет", "никакая"):
            return None
        by_title = {}
        for title in titles:
            by_title.setdefault(_normalize(title), title)
        if key in by_title:
            return by_title[key]
        for title, aliases in (hints or {}).items():
            if title not in titles:
                continue
            if isinstance(aliases, str):
                aliases = [aliases]
            for alias in aliases:
                if _normalize(alias) == key:
                    return title
        return None

    @staticmethod
    def _match_category(value, categories: list[str] | None) -> str | None:
        if not isinstance(value, str):
            return None
        key = _normalize(value).strip(" \t\"'«»")
        if not key or key in ("null", "none", "нет", "никакая", "любая"):
            return None
        by_cat = {}
        for cat in categories or []:
            if str(cat).strip():
                by_cat.setdefault(_normalize(cat), str(cat))
        if key in by_cat:
            return by_cat[key]
        for norm, title in by_cat.items():
            if len(key) >= 4 and len(norm) >= 4 and (key in norm or norm in key):
                return title
        for norm, title in by_cat.items():
            if len(key) >= 4 and len(norm) >= 4 and key[:4] == norm[:4]:
                return title
        return None

    # -- HTTP ---------------------------------------------------------------

    def _post_chat(self, payload: dict) -> dict:
        url = self.base_url + "/api/chat"
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=body,
            headers={"Content-Type": "application/json; charset=utf-8"},
            method="POST",
        )
        try:
            with self._opener.open(req, timeout=self.timeout) as resp:
                raw = resp.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as exc:
            detail = ""
            try:
                detail = exc.read().decode("utf-8", "replace")
            except Exception:
                pass
            # Старое/необычное API может не знать поле "think" — повторяем без него.
            if exc.code == 400 and "think" in detail.lower() and "think" in payload:
                _emit(self.log, "LLM: API не приняло поле think, повторяю без него")
                self._send_think = False
                payload = {k: v for k, v in payload.items() if k != "think"}
                body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
                req = urllib.request.Request(
                    url,
                    data=body,
                    headers={"Content-Type": "application/json; charset=utf-8"},
                    method="POST",
                )
                with self._opener.open(req, timeout=self.timeout) as resp:
                    raw = resp.read().decode("utf-8", "replace")
            else:
                raise RuntimeError(f"HTTP {exc.code}: {detail[:200]}") from exc
        data = json.loads(raw)
        if not isinstance(data, dict):
            raise ValueError("ответ /api/chat не является объектом")
        if data.get("error"):
            raise RuntimeError(str(data["error"])[:200])
        return data

    # -- основной метод ------------------------------------------------------

    def interpret(
        self,
        text: str,
        titles: list[str],
        running_titles: list[str] | None = None,
        hints: dict[str, list[str]] | None = None,
        installed_titles: list[str] | None = None,
        categories: list[str] | None = None,
    ) -> dict | None:
        """Разбирает фразу в {"intent": ..., "game": ..., "category": ...} или None при сбое.

        titles — все известные названия игр (включая неустановленные).
        running_titles — что сейчас запущено (для «закрой эту игру»).
        hints — {точное название: [алиасы]}.
        installed_titles — необязательный список установленных; в промпт не выводится
        как ограничение, чтобы модель не отказывалась от игр из общего списка.
        categories — категории игр для intent recommend.
        """
        try:
            phrase = str(text or "").strip()
            if not phrase:
                return None
            titles = [str(t) for t in (titles or []) if str(t).strip()]
            if not titles:
                return None
            running = [str(t) for t in (running_titles or []) if str(t).strip()]
            hints = hints or {}
            cats = [str(c) for c in (categories or []) if str(c).strip()]
            self.installed_titles = list(installed_titles) if installed_titles is not None else None

            system = self._build_system_prompt(titles, running, hints, cats)
            payload = {
                "model": self.model,
                "messages": [
                    {"role": "system", "content": system},
                    {"role": "user", "content": phrase},
                ],
                "stream": False,
                "format": "json",
                "keep_alive": self.keep_alive,
                "options": {
                    "temperature": 0,
                    "num_ctx": self.num_ctx,
                    "num_predict": 120,
                },
            }
            if self._send_think:
                payload["think"] = False

            started = time.monotonic()
            data = self._post_chat(payload)
            elapsed = time.monotonic() - started

            message = data.get("message")
            raw = message.get("content") if isinstance(message, dict) else None
            if raw is None:
                raw = data.get("response")
            obj = _extract_json_object(raw)
            if obj is None:
                _emit(self.log, f"LLM: не JSON в ответе на «{phrase}»: {str(raw)[:160]!r}")
                return None

            intent = obj.get("intent")
            intent = str(intent).strip().lower() if isinstance(intent, str) else ""
            if intent not in ALLOWED_INTENTS:
                _emit(self.log, f"LLM: неизвестный intent {obj.get('intent')!r} на «{phrase}»")
                return None

            game = self._match_game(obj.get("game"), titles, hints)
            if intent not in GAME_INTENTS:
                game = None
            category = self._match_category(obj.get("category"), cats) if intent == "recommend" else None

            result = {"intent": intent, "game": game, "category": category}
            _emit(
                self.log,
                f"LLM: «{phrase}» → {result} ({elapsed:.2f} с)",
            )
            return result
        except Exception as exc:
            _emit(self.log, f"LLM: ошибка разбора «{str(text)[:100]}»: {exc}")
            return None
