# -*- coding: utf-8 -*-
"""
Deleted Saver — плагин для exteraGram.

Ловит удалённые и изменённые сообщения и пересылает их в выбранную группу с темами (forum).
Для каждого чата создаётся отдельная тема с названием чата. Если чат переименовали —
тема переименовывается тоже.

Команды (пишутся в любом чате, сообщение не отправляется):
  .ds          — окно настроек (цвет мусорки, что пишет юзербот) — самый простой способ
  .ds settings — то же самое окно
  .ds set      — сделать ТЕКУЩИЙ чат группой назначения (нужна группа с включёнными темами)
  .ds status   — статус
  .ds ignore   — вкл/выкл игнор текущего чата
  .ds ignored  — список игнорируемых чатов
  .ds sync     — принудительно проверить переименования
  .ds purge <чат> — стереть чат целиком (кэш, правки, воркер)
  .ds purge <чат> <с> <по> — то же за промежуток времени (дата ДД.ММ необязательна)
  .ds clear-edits [чат] — скрыть историю правок до сейчас (всю или по чату)
  .ds test-dialog — показать диалог перезапуска сразу, не дожидаясь обновления (для проверки вида)
  .ds devices  — где сейчас запущены плагин и юзербот (последний «пульс»)
  .ds clear    — очистить кэш сообщений
  .ds help     — полный список команд
"""
import base64
import json
import queue
import random
import sqlite3
import threading
import time
import traceback
import os

import re
import shutil
import collections

from java import jclass, dynamic_proxy, jarray, jbyte, jint

from base_plugin import BasePlugin, HookResult, HookStrategy, MethodHook
from android_utils import run_on_ui_thread, log
from ui.bulletin import BulletinHelper
from ui.settings import Header, Switch, Text, Divider

try:
    from hook_utils import find_class
except Exception:  # pragma: no cover
    find_class = None

__id__ = "deleted_saver"
__name__ = "Deleted Saver"
__description__ = "Сохраняет удалённые и изменённые сообщения в группу с темами (тема = чат, переименование синхронизируется)"
__author__ = "Nick"
__version__ = "1.16.4"
__min_version__ = "11.9.0"

CACHE_LIMIT = 50000
EDITS_LIMIT = 20000
MAX_DELETE_BATCH = 30
MEDIA_MAX_MB = 50            # больше не скачиваем (видео/файлы)
MEDIA_WAIT = 120             # сколько ждать скачивания, сек
MEDIA_TTL = 3 * 24 * 3600    # неудалённые копии живут не дольше 3 суток
# ── БУФЕР: чаты, медиа из которых сразу пересылается в «тему без названия» (General) ──
# Отключено (пусто) — пересылка из выбранных чатов больше не делается. Остальной код буфера
# (_is_buf_chat/_buf_forward/_buf_move/...) остался в файле неактивным: пустой список — он
# нигде не срабатывает. Понадобится снова — впиши сюда id чата (число) или часть названия/юзернейма.
# Пример: BUFFER_CHATS = [123456789, "Колюня", "@username"]
BUFFER_CHATS = []
BUFFER_KINDS = ("photo", "voice", "round", "video")
RELAY_MEDIA = True           # возвращать в чат фото/голосовые/кружки/видео из воркера (False — только подпись)
BUFFER_TTL_H = 10            # копия в General, которую так и не пришлось переносить, стирается через столько часов
MEDIA_CAP_MB = 1024           # общий лимит папки с копиями


# ───────────────────────── helpers ─────────────────────────

def _log(msg):
    try:
        log("[DeletedSaver] " + str(msg))
    except Exception:
        pass


def _jlist(lst):
    """Java List -> list Python (ArrayList в Chaquopy не всегда итерируется)."""
    if lst is None:
        return []
    try:
        return [lst.get(i) for i in range(int(lst.size()))]
    except Exception:
        try:
            return list(lst)
        except Exception:
            return []


STATE = {"hooks_nc": 0, "hooks_del": 0, "seen": 0, "cached": 0, "dels": 0, "sent": 0,
         "hooks_upd": 0, "hooks_time": 0, "hooks_push": 0, "hooks_bubble": 0, "time_methods": "", "menu": 0, "media_jobs": 0, "media_skip": "",
         "media_ok": 0, "media_fail": 0, "media_sent": 0, "last_error": ""}


_LOG_SINK = [None]


def _err_line(tb):
    """Строка с самой ошибкой: не хвост стека («at com.android…»), а исключение с текстом."""
    lines = [l for l in tb.strip().splitlines() if l.strip()]
    pick = [l for l in lines if not l.lstrip().startswith(("at ", "File ", "Traceback", "..."))
            and not l.startswith("    ")]
    where = ""
    for l in lines:
        if l.lstrip().startswith("File ") and "deleted_saver" in l:
            where = l.strip()  # последний свой кадр
    msg = (pick[-1] if pick else (lines[-1] if lines else "?"))
    m = re.search(r"line (\d+), in (\w+)", where)
    return ("%s [%s:%s]" % (msg, m.group(2), m.group(1)) if m else msg)[:300]


def _fail(tb):
    line = ""
    try:
        line = _err_line(tb)
        STATE["last_error"] = line
    except Exception:
        pass
    _log(tb)
    try:
        if _LOG_SINK[0] is not None and line and STATE.get("_last_logged") != line:
            STATE["_last_logged"] = line
            _LOG_SINK[0]("ОШИБКА: " + line)
    except Exception:
        pass


def _class(name):
    """java.lang.Class по имени."""
    if find_class is not None:
        try:
            c = find_class(name)
            if c is not None and hasattr(c, "getDeclaredMethods"):
                return c
        except Exception:
            pass
    return jclass("java.lang.Class").forName(name)


def _get_field(obj, name):
    c = obj.getClass()
    while c is not None:
        try:
            f = c.getDeclaredField(name)
            f.setAccessible(True)
            return f.get(obj)
        except Exception:
            c = c.getSuperclass()
    return None


_TL_PKGS = [
    "org.telegram.tgnet.TLRPC$",
    "org.telegram.tgnet.tl.TL_forum$",
    "org.telegram.tgnet.tl.TL_channels$",
    "org.telegram.tgnet.tl.TL_messages$",
]


_TL_CACHE = {}
_DEX_INDEX = None
_DEX_ALL = []


def _dex_index():
    """Индекс всех TL_* классов из dex приложения: короткое имя -> [полные имена]."""
    global _DEX_INDEX
    if _DEX_INDEX is not None:
        return _DEX_INDEX
    idx = {}
    try:
        ctx = jclass("org.telegram.messenger.ApplicationLoader").applicationContext
        info = ctx.getApplicationInfo()
        paths = [str(info.sourceDir)]
        try:
            sp = info.splitSourceDirs
            if sp is not None:
                for i in range(len(sp)):
                    paths.append(str(sp[i]))
        except Exception:
            pass
        DexFile = jclass("dalvik.system.DexFile")
        for p in paths:
            try:
                df = DexFile(p)
                en = df.entries()
                while en.hasMoreElements():
                    n = str(en.nextElement())
                    if n.startswith("org.telegram.tgnet") or n.startswith("org.telegram.messenger"):
                        _DEX_ALL.append(n)
                    if "TL_" in n:
                        short = n.split("$")[-1].split(".")[-1]
                        idx.setdefault(short, []).append(n)
                df.close()
            except Exception:
                _fail(traceback.format_exc())
    except Exception:
        _fail(traceback.format_exc())
    _DEX_INDEX = idx
    return idx


def _tl(name):
    c = _TL_CACHE.get(name)
    if c is not None:
        return c
    for p in _TL_PKGS:
        try:
            c = jclass(p + name)
            break
        except Exception:
            c = None
    if c is None:
        for full in _dex_index().get(name, []):
            try:
                c = jclass(full)
                break
            except Exception:
                c = None
    if c is None and name.startswith("TL_") and "_" in name[3:]:
        # новый формат имён: TL_channels_createForumTopic -> TL_channels$createForumTopic
        grp, meth = name[3:].split("_", 1)
        for full in _dex_index().get(meth, []):
            if ("TL_" + grp + "$") in full:
                try:
                    c = jclass(full)
                    break
                except Exception:
                    c = None
    if c is None:
        raise RuntimeError("TL class not found: %s (индекс dex: %d классов)" % (name, len(_dex_index())))
    _TL_CACHE[name] = c
    return c


def _chunks(s, n=3800):
    out = []
    while len(s) > n:
        cut = s.rfind("\n", 0, n)
        if cut < n // 2:
            cut = n
        out.append(s[:cut])
        s = s[cut:].lstrip("\n")
    out.append(s)
    return out


def _fmt_time(ts):
    try:
        return time.strftime("%d.%m.%Y %H:%M", time.localtime(int(ts)))
    except Exception:
        return "?"


RequestDelegate = jclass("org.telegram.tgnet.RequestDelegate")


class _Run(dynamic_proxy(jclass("java.lang.Runnable"))):
    def __init__(self, fn):
        super().__init__()
        self.fn = fn

    def run(self):
        try:
            self.fn()
        except BaseException:
            _fail(traceback.format_exc())


class _SeekListener(dynamic_proxy(jclass("android.widget.SeekBar$OnSeekBarChangeListener"))):
    def __init__(self, fn):
        super().__init__()
        self.fn = fn

    def onProgressChanged(self, bar, progress, from_user):
        try:
            self.fn()
        except Exception:
            _fail(traceback.format_exc())

    def onStartTrackingTouch(self, bar):
        pass

    def onStopTrackingTouch(self, bar):
        pass


class _Delegate(dynamic_proxy(RequestDelegate)):
    def __init__(self, fn):
        super().__init__()
        self.fn = fn

    def run(self, response, error):
        try:
            self.fn(response, error)
        except Exception:
            _fail(traceback.format_exc())


class _NotifHook(MethodHook):
    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            self.p._on_notification(param)
        except Exception:
            _fail(traceback.format_exc())


class _DeleteHook(MethodHook):
    """Запоминает id сообщений, которые удаляю Я сам, чтобы их не пересылать."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            acc = _get_field(param.thisObject, "currentAccount")
            for a in param.args:
                if a is not None and a.getClass().getName() == "java.util.ArrayList":
                    now = time.time()
                    for x in _jlist(a):
                        self.p.self_deleted[(int(acc), int(x))] = now
                    break
        except Exception:
            _fail(traceback.format_exc())


# ───────────────────────── plugin ─────────────────────────

class _UpdatesHook(MethodHook):
    """Перед обработкой обновлений вырезает из TL_updateDeleteMessages id сообщений из личных чатов —
    тогда Telegram не удалит их ни из базы, ни из открытого чата (как в AyuGram)."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            self.p._on_updates(param)
        except Exception:
            _fail(traceback.format_exc())


class _ErrHook(MethodHook):
    """AlertsCreator.processError(acc, error, fragment, request, ...): пишем в журнал ошибки отправки/пересылки."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            err = param.args[1]
            req = param.args[3]
            rn = str(req.getClass().getSimpleName()) if req is not None else "?"
            if any(x in rn for x in ("orward", "sendMessage", "sendMedia", "sendMultiMedia", "ForumTopic")):
                txt = str(getattr(err, "text", "") or "")
                self.p._mlog("ОШИБКА Telegram: %s (%s)" % (txt[:60], rn[:40]))
                STATE["last_error"] = "tg: %s (%s)" % (txt[:60], rn[:40])
        except Exception:
            pass


_RELAY = {"cfg": None}
CONFIG_PREFIX = "DS-CONFIG:"
SETTINGS_PREFIX = "DS-SETTINGS:"
HELLO_PREFIX = "DS-HELLO:"
ACK_PREFIX = "DS-ACK:"
SERVICE_PREFIXES = (CONFIG_PREFIX, SETTINGS_PREFIX, HELLO_PREFIX, ACK_PREFIX)


def _relay_cfg():
    """Адрес/токен/ключ воркера: из загрузчика (RELAY_URL, RELAY_TOKEN, RELAY_KEY) либо из настроек плагина,
    куда их кладёт сообщение DS-CONFIG из «Избранного» (его пишет юзербот). В репозитории их нет."""
    g = globals()
    u, t, k = g.get("RELAY_URL"), g.get("RELAY_TOKEN"), g.get("RELAY_KEY")
    if u and t and k and "ВАШ" not in str(u):
        return str(u).rstrip("/"), str(t), str(k)
    return _RELAY["cfg"]


def _relay_get(url, token, timeout=15):
    c = jclass("java.net.URL")(url).openConnection()
    c.setConnectTimeout(timeout * 1000)
    c.setReadTimeout(timeout * 1000)
    c.setRequestProperty("x-token", token)
    code = int(c.getResponseCode())
    if code != 200:
        raise RuntimeError("воркер ответил HTTP %d" % code)
    ins = c.getInputStream()
    bos = jclass("java.io.ByteArrayOutputStream")()
    buf = jarray(jbyte)(65536)
    while True:
        n = int(ins.read(buf))
        if n < 0:
            break
        bos.write(buf, 0, n)
    ins.close()
    return bytes(b & 0xFF for b in bos.toByteArray()).decode("utf-8")


def _relay_post(url, token, body, timeout=15):
    c = jclass("java.net.URL")(url).openConnection()
    c.setRequestMethod("POST")
    c.setConnectTimeout(timeout * 1000)
    c.setReadTimeout(timeout * 1000)
    c.setRequestProperty("x-token", token)
    c.setRequestProperty("content-type", "application/json")
    c.setDoOutput(True)
    out = c.getOutputStream()
    out.write(_jbytes(json.dumps(body).encode("utf-8")))
    out.close()
    code = int(c.getResponseCode())
    if code != 200:
        raise RuntimeError("воркер ответил HTTP %d" % code)
    ins = c.getInputStream()
    bos = jclass("java.io.ByteArrayOutputStream")()
    buf = jarray(jbyte)(4096)
    while True:
        n = int(ins.read(buf))
        if n < 0:
            break
        bos.write(buf, 0, n)
    ins.close()
    return bytes(b & 0xFF for b in bos.toByteArray()).decode("utf-8")


def _relay_claim(key):
    """«Кто первый»: когда плагин запущен на двух устройствах одного аккаунта, событие отправляет только одно.
    Нет воркера или ошибка связи — отправляем (лучше дубль, чем потеря)."""
    cfg = _relay_cfg()
    if not cfg:
        return True
    try:
        c = jclass("java.net.URL")(cfg[0] + "/claim").openConnection()
        c.setRequestMethod("POST")
        c.setConnectTimeout(6000)
        c.setReadTimeout(6000)
        c.setRequestProperty("x-token", cfg[1])
        c.setRequestProperty("content-type", "application/json")
        c.setDoOutput(True)
        out = c.getOutputStream()
        out.write(_jbytes(json.dumps({"k": key}).encode("utf-8")))
        out.close()
        if int(c.getResponseCode()) != 200:
            return True
        ins = c.getInputStream()
        bos = jclass("java.io.ByteArrayOutputStream")()
        buf = jarray(jbyte)(1024)
        while True:
            n = int(ins.read(buf))
            if n < 0:
                break
            bos.write(buf, 0, n)
        ins.close()
        body = bytes(b & 0xFF for b in bos.toByteArray()).decode("utf-8")
        return bool(json.loads(body).get("first", True))
    except Exception:
        return True


def _jbytes(b):
    return jarray(jbyte)([x - 256 if x > 127 else x for x in b])


def _relay_decrypt(key_b64, blob):
    """base64(nonce12 + AES-GCM(json)) -> dict (формат юзербота)."""
    return json.loads(_relay_decrypt_bytes(key_b64, blob).decode("utf-8"))


def _relay_decrypt_bytes(key_b64, blob):
    raw = base64.b64decode(blob)
    key = base64.b64decode(key_b64)
    Cipher = jclass("javax.crypto.Cipher")
    c = Cipher.getInstance("AES/GCM/NoPadding")
    c.init(2, jclass("javax.crypto.spec.SecretKeySpec")(_jbytes(key), "AES"),
           jclass("javax.crypto.spec.GCMParameterSpec")(128, _jbytes(raw[:12])))
    out = c.doFinal(_jbytes(raw[12:]))
    return bytes(b & 0xFF for b in out)


_KIND_LABEL = {"photo": "📷 Фото", "video": "🎬 Видео", "voice": "🎤 Голосовое", "round": "⭕ Видеосообщение",
               "sticker": "🙂 Стикер", "gif": "GIF", "audio": "🎵 Музыка", "file": "📎 Файл",
               "geo": "📍 Геопозиция", "contact": "👤 Контакт", "poll": "📊 Опрос"}


class _HistHook(MethodHook):
    """ChatActivity.didReceivedNotification: при messagesDidLoad (история чата) добавляет в список
    сохранённые удалённые сообщения, которых нет в ответе сервера (как AyuHistoryHook в AyuGram)."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            if int(param.args[0]) != self.p.ID_LOAD:
                return
            self.p._history_merge(int(param.args[1]), param.args[2])
        except Exception:
            _fail(traceback.format_exc())


class _HintClick(dynamic_proxy(jclass("android.view.View$OnClickListener"))):
    def __init__(self, fn):
        super().__init__()
        self.fn = fn

    def onClick(self, v):
        try:
            self.fn()
        except Exception:
            _fail(traceback.format_exc())


class _HintHook(MethodHook):
    """DialogsActivity.updateDialogsHint(): после него рисуем в верхней панели (под папками) плашку «доступно обновление»."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def after_hooked_method(self, param):
        try:
            self.p._on_dialogs_hint(param)
        except Exception:
            _fail(traceback.format_exc())


class _PushDelHook(MethodHook):
    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            self.p._on_push_delete(param)
        except Exception:
            _fail(traceback.format_exc())


class _BubbleHook(MethodHook):
    """drawBackgroundInternal(Canvas, boolean): отмечает, что сейчас рисуется фон сохранённого сообщения,
    и после отрисовки обводит пузырь контрастной рамкой."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin
        self.md = None

    def before_hooked_method(self, param):
        self.md = None
        self.p.ghost_alpha = None
        try:
            p = self.p
            if not (p.kept or p.kept_remote) or not p.get_setting("bubble_ghost", False):
                return
            cell = param.thisObject
            mo = cell.getMessageObject()
            if mo is None or not p.is_kept(mo):
                return
            p.ghost_alpha = 128
            self.md = cell.currentBackgroundDrawable
        except Exception:
            _fail(traceback.format_exc())

    def after_hooked_method(self, param):
        md = self.md
        self.p.ghost_alpha = None
        if md is None:
            return
        self.md = None
        try:
            md.setAlpha(255)
            canvas = param.args[0]
            path = md.makePath()
            if path is not None:
                halo, line = self.p._stroke_paint(float(param.thisObject.getResources().getDisplayMetrics().density))
                canvas.drawPath(path, halo)
                canvas.drawPath(path, line)
        except Exception:
            _fail(traceback.format_exc())


class _DrawCachedHook(MethodHook):
    """MessageDrawable.drawCached: клетка сама выставляет alpha=255 прямо перед отрисовкой,
    поэтому прозрачность задаём здесь, внутри."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def before_hooked_method(self, param):
        try:
            a = self.p.ghost_alpha
            if a is not None:
                param.thisObject.setAlpha(a)
        except Exception:
            _fail(traceback.format_exc())


class _MeasureHook(MethodHook):
    """measureTime(MessageObject): после неё дописываем 🗑 в currentTimeString и расширяем ширину."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def after_hooked_method(self, param):
        try:
            if not (self.p.kept or self.p.kept_remote):
                return
            mo = param.args[0]
            if not self.p.is_kept(mo):
                return
            cell = param.thisObject
            cls = cell.getClass()
            while cls is not None and str(cls.getSimpleName()) != "ChatMessageCell":
                cls = cls.getSuperclass()
            f = cls.getDeclaredField("currentTimeString")
            f.setAccessible(True)
            cur = f.get(cell)
            if cur is None:
                return
            paint = jclass("org.telegram.ui.ActionBar.Theme").chat_timePaint
            import math
            sb = jclass("android.text.SpannableStringBuilder")()
            try:
                dr = self.p._pixel_trash(float(paint.getTextSize()))
                sb.append("\uFFFC")
                sb.setSpan(jclass("android.text.style.ImageSpan")(dr, 1), 0, 1, 33)
                sb.append(" ")
                extra = int(dr.getBounds().width()) + int(math.ceil(paint.measureText(" ")))
            except Exception:
                _fail(traceback.format_exc())
                sb = jclass("android.text.SpannableStringBuilder")()
                sb.append("🗑 ")
                extra = int(math.ceil(paint.measureText("🗑 ")))
            sb.append(cur)
            f.set(cell, sb)
            for name in ("timeTextWidth", "timeWidth"):
                g = cls.getDeclaredField(name)
                g.setAccessible(True)
                g.setInt(cell, int(g.getInt(cell)) + extra)
        except Exception:
            _fail(traceback.format_exc())


class _TimeHook(MethodHook):
    """Добавляет значок 🗑 к времени у сохранённых удалённых сообщений."""

    def __init__(self, plugin):
        super().__init__()
        self.p = plugin

    def after_hooked_method(self, param):
        try:
            if not (self.p.kept or self.p.kept_remote):
                return
            cur = None
            for a in param.args:
                if a is not None and str(a.getClass().getSimpleName()) == "MessageObject":
                    cur = a
                    break
            if cur is None:
                return
            res = param.getResult()
            if res is None:
                return
            if self.p.is_kept(cur):
                sb = jclass("android.text.SpannableStringBuilder")()
                sb.append("")
                res = param.getResult()
                if res is not None:
                    sb.append(res)
                param.setResult(sb)
        except Exception:
            _fail(traceback.format_exc())


# Эти значения заставляют плагин работать одинаково у всех, настройки в приложении их не меняют.
# Хочешь изменить — правь здесь (в файле на GitHub), обновление приедет само.
FORCED_SETTINGS = {
    "enabled": True,
    "save_deleted": True,
    "save_edited": True,
    "kind_private": True,
    "kind_group": True,
    "kind_channel": False,
    "reuse_topics": True,
    "keep_private": True,       # удалённые остаются в чате (как в AyuGram)
    "hist_always": True,        # «История» у всех сообщений
    "bubble_ghost": True,       # прозрачный пузырь у удалённых
    "save_media": True,
    "media_photo": True,
    "media_voice": True,
    "media_round": True,
    "media_video": True,
    "keep_forward": True,       # удалённые из личных чатов тоже пересылаются в группу
    "save_own": True,           # мои сообщения тоже сохраняются
    # НЕ заблокирован и остаётся по умолчанию: media_file
}


class DeletedSaverPlugin(BasePlugin):

    # ----- настройки: всё нужное включено и заблокировано, меняется только цвет мусорки -----
    def get_setting(self, key, default=None):
        if key == "kind_channel":
            return bool(super().get_setting("relay_channels", False))  # каналы — по тому же переключателю, что и у юзербота
        if key in FORCED_SETTINGS:
            return FORCED_SETTINGS[key]
        return super().get_setting(key, default)

    # ----- lifecycle -----
    def on_plugin_load(self):
        self._hint_acts = []
        self._hint_method = None
        self._update_pending = None
        self._banner_started = False
        self.q = queue.Queue()
        self.self_deleted = {}
        self.buf_lock = threading.Lock()
        self.buf_event = threading.Event()
        self.buf_wait = None      # (acc, chan, mid, ts): ждём временную копию пересылки
        self.buf_temp = {}        # временный id копии -> (acc, chan, mid)
        self.buf_mo = {}          # (acc, chan, mid) -> MessageObject копии в General
        self.buf_own = {}         # временный id моего сообщения -> dialog (ждём настоящий id)
        self._extra = {}          # (acc, mid) -> dialog для сохранённых, которых не было в кэше плагина
        self.lock = threading.Lock()
        self._warn_ts = 0
        self._alive_ts = {}
        self._rename_ts = 0
        self._insert_count = 0
        self.mq = queue.Queue()
        self.rekeyed = {}
        self.mlog = collections.deque(maxlen=25)
        self.ghost_alpha = None
        self.msem = threading.Semaphore(3)
        self.to_delete = []
        self._sweep_ts = 0
        _LOG_SINK[0] = self._mlog
        self._init_consts()
        self._init_db()
        self.worker = threading.Thread(target=self._worker, daemon=True)
        self.worker.start()
        self.mworker = threading.Thread(target=self._media_worker, daemon=True)
        self.mworker.start()
        self.add_on_send_message_hook()
        try:
            self._install_hooks()
        except Exception:
            _fail(traceback.format_exc())
        self._add_history_item()
        try:
            saved = json.loads(str(self.get_setting("relay_cfg", "") or "null"))
            if saved and saved.get("u") and saved.get("t") and saved.get("k"):
                _RELAY["cfg"] = (str(saved["u"]).rstrip("/"), str(saved["t"]), str(saved["k"]))
        except Exception:
            pass
        self._relay_started = False
        self._update_pending = None
        self._banner_started = False
        threading.Thread(target=lambda: (time.sleep(15), self._check_update_pending()), daemon=True).start()
        self._relay_start()
        threading.Thread(target=self._relay_scan_saved, daemon=True).start()
        threading.Thread(target=self._hello_loop, daemon=True).start()
        threading.Thread(target=lambda: (time.sleep(25), self._push_opts()), daemon=True).start()
        _log("loaded")
        self._mlog("— плагин запущен, версия %s —" % __version__)

    def on_plugin_unload(self):
        try:
            self.q.put(None)
            self.mq.put(None)
        except Exception:
            pass

    def _init_consts(self):
        NC = jclass("org.telegram.messenger.NotificationCenter")
        MC = jclass("org.telegram.messenger.MessagesController")
        self.ID_NEW = getattr(NC, "didReceiveNewMessages", -1)
        self.ID_DELETED = getattr(NC, "messagesDeleted", -1)
        self.ID_REPLACE = getattr(NC, "replaceMessagesObjects", -1)
        self.ID_LOAD = getattr(NC, "messagesDidLoad", -1)
        self.ID_IFACE = getattr(NC, "updateInterfaces", -1)
        self.ID_RECV = getattr(NC, "messageReceivedByServer", -1)
        self.NAME_MASK = int(getattr(MC, "UPDATE_MASK_CHAT_NAME", 16)) | int(getattr(MC, "UPDATE_MASK_NAME", 1))

    def _init_db(self):
        base = jclass("org.telegram.messenger.ApplicationLoader").applicationContext.getFilesDir().getAbsolutePath()
        path = os.path.join(str(base), "deleted_saver.db")
        self.db = sqlite3.connect(path, check_same_thread=False)
        self.db.row_factory = sqlite3.Row
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS msgs("
            "acc INT, chan INT, mid INT, dialog INT, sender_id INT, sender TEXT, "
            "text TEXT, media TEXT, date INT, edit_date INT, out INT, "
            "PRIMARY KEY(acc, chan, mid))"
        )
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS topics("
            "acc INT, dialog INT, target INT, topic INT, title TEXT, "
            "PRIMARY KEY(acc, dialog, target))"
        )
        # миграция: колонки для медиа
        have = {r[1] for r in self.db.execute("PRAGMA table_info(msgs)").fetchall()}
        for col, typ in (("kind", "TEXT"), ("media_path", "TEXT"), ("doc", "BLOB")):
            if col not in have:
                self.db.execute("ALTER TABLE msgs ADD COLUMN %s %s" % (col, typ))
        self.db.commit()
        self.media_dir = os.path.join(str(base), "deleted_saver_media")
        os.makedirs(self.media_dir, exist_ok=True)
        # сообщения, которые собеседник удалил, а мы оставили в чате (личные чаты, как в AyuGram)
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS kept(acc INT, mid INT, dialog INT, ts INT, PRIMARY KEY(acc, mid))")
        self.db.commit()
        self.kept = set((r["acc"], r["mid"]) for r in self.db.execute("SELECT acc, mid FROM kept").fetchall())
        self.kept_remote = set()   # (acc, dialog, mid) для групп и каналов, возвращённых с воркера
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS buf(acc INT, chan INT, mid INT, dialog INT, copy_id INT, ts INT, "
            "PRIMARY KEY(acc, chan, mid))")
        self.db.commit()
        # удалённые сообщения, которые записал юзербот на втором телефоне (воркер ds-relay)
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS remote(chat INT, mid INT, ts INT, del_ts INT, js TEXT, PRIMARY KEY(chat, mid))")
        self.db.execute("CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT)")
        self.db.commit()
        # история правок: каждая запись — «было → стало» с временем правки
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS edits(acc INT, chan INT, mid INT, dialog INT, ts INT, old TEXT, new TEXT)")
        self.db.execute("CREATE INDEX IF NOT EXISTS edits_idx ON edits(acc, chan, mid)")
        self.db.commit()

    def _install_hooks(self):
        nc = _class("org.telegram.messenger.NotificationCenter")
        n = 0
        for m in nc.getDeclaredMethods():
            if m.getName() == "postNotificationName":
                pt = m.getParameterTypes()
                if len(pt) == 2 and pt[0].getName() == "int":
                    self.hook_method(m, _NotifHook(self))
                    n += 1
        STATE["hooks_nc"] = n
        _log("NotificationCenter hooks: %d" % n)
        try:
            mc = _class("org.telegram.messenger.MessagesController")
            d = 0
            for m in mc.getDeclaredMethods():
                if m.getName() == "deleteMessages":
                    self.hook_method(m, _DeleteHook(self))
                    d += 1
            STATE["hooks_del"] = d
            _log("deleteMessages hooks: %d" % d)
            u = 0
            for m in mc.getDeclaredMethods():
                if m.getName() == "processUpdateArray":
                    self.hook_method(m, _UpdatesHook(self))
                    u += 1
            STATE["hooks_upd"] = u
            _log("processUpdateArray hooks: %d" % u)
            bp = 0
            for m in mc.getDeclaredMethods():
                if m.getName() == "deleteMessagesByPush":
                    self.hook_method(m, _PushDelHook(self))
                    bp += 1
            STATE["hooks_push"] = bp
            try:
                ca = _class("org.telegram.ui.ChatActivity")
                hh = 0
                for m in ca.getDeclaredMethods():
                    pts = m.getParameterTypes()
                    if str(m.getName()) == "didReceivedNotification" and len(pts) == 3:
                        self.hook_method(m, _HistHook(self))
                        hh += 1
                STATE["hooks_hist"] = hh
                _log("history hooks: %d" % hh)
            except Exception:
                _fail(traceback.format_exc())
            try:
                da = _class("org.telegram.ui.DialogsActivity")
                hn = 0
                for m in da.getDeclaredMethods():
                    if str(m.getName()) == "updateDialogsHint" and len(m.getParameterTypes()) == 0:
                        m.setAccessible(True)
                        self._hint_method = m
                        self.hook_method(m, _HintHook(self))
                        hn += 1
                STATE["hooks_hint"] = hn
                _log("hint hooks: %d" % hn)
            except Exception:
                _fail(traceback.format_exc())
            try:
                ac = _class("org.telegram.ui.Components.AlertsCreator")
                for m in ac.getDeclaredMethods():
                    if str(m.getName()) == "processError" and len(m.getParameterTypes()) == 5:
                        self.hook_method(m, _ErrHook(self))
            except Exception:
                _fail(traceback.format_exc())
        except Exception:
            _fail(traceback.format_exc())
        try:
            cell = _class("org.telegram.ui.Cells.ChatMessageCell")
            t = 0
            names = []
            for m in cell.getDeclaredMethods():
                nm = str(m.getName())
                if "time" not in nm.lower():
                    continue
                rt = str(m.getReturnType().getName())
                if rt not in ("java.lang.CharSequence", "java.lang.String"):
                    continue
                pts = [str(x.getName()) for x in m.getParameterTypes()]
                if not any(x.endswith(".MessageObject") for x in pts):
                    continue
                names.append("%s(%s)" % (nm, ", ".join(x.split(".")[-1] for x in pts)))
                self.hook_method(m, _TimeHook(self))
                t += 1
            bb = 0
            for m in cell.getDeclaredMethods():
                pts = m.getParameterTypes()
                if (str(m.getName()) == "drawBackgroundInternal" and len(pts) == 2
                        and str(pts[0].getName()) == "android.graphics.Canvas"
                        and str(pts[1].getName()) == "boolean"):
                    self.hook_method(m, _BubbleHook(self))
                    bb += 1
            try:
                dd = 0
                md_cls = _class("org.telegram.ui.ActionBar.MessageDrawable")
                for m in md_cls.getDeclaredMethods():
                    if str(m.getName()) in ("drawCached", "draw") and len(m.getParameterTypes()) >= 1:
                        pts = m.getParameterTypes()
                        if str(pts[0].getName()) == "android.graphics.Canvas":
                            self.hook_method(m, _DrawCachedHook(self))
                            dd += 1
            except Exception:
                _fail(traceback.format_exc())
                dd = -1
            STATE["hooks_bubble"] = "%d+%d" % (bb, dd)
            for m in cell.getDeclaredMethods():
                pts = m.getParameterTypes()
                if (str(m.getName()) == "measureTime" and len(pts) == 1
                        and str(pts[0].getName()).endswith(".MessageObject")):
                    self.hook_method(m, _MeasureHook(self))
                    names.append("measureTime(MessageObject)")
                    t += 1
            STATE["time_methods"] = "; ".join(names)
            STATE["hooks_time"] = t
            _log("timeString hooks: %d" % t)
        except Exception:
            _fail(traceback.format_exc())

    # ----- settings -----
    def _target(self):
        try:
            v = self.get_setting("target", "")
            return int(v) if str(v).strip() else 0
        except Exception:
            return 0

    def _account(self):
        """Аккаунт, к которому привязан плагин (None — пока не выбран)."""
        try:
            v = str(self.get_setting("account", "")).strip()
            return int(v) if v else None
        except Exception:
            return None

    def _ignored(self):
        try:
            return set(int(x) for x in json.loads(self.get_setting("ignored", "[]")))
        except Exception:
            return set()

    def _set_ignored(self, s):
        self.set_setting("ignored", json.dumps(sorted(s)))

    def create_settings(self):
        t = self._target()
        upd = globals().get("UPDATE_INFO") or {}
        return [
            Header(text="Deleted Saver"),
            Text(text="Цвет мусорки: " + self._trash_hex(), on_click=lambda v: self._pick_color()),
            Divider(text="Остальные настройки заблокированы и включены"),
            Header(text="Что записывает юзербот"),
            Switch(key="relay_groups", text="Группы", default=False,
                   subtext="Удалённое из групп возвращается в чат", on_change=lambda v: self._opts_changed()),
            Switch(key="relay_channels", text="Каналы", default=False,
                   subtext="Удалённые посты каналов", on_change=lambda v: self._opts_changed()),
            Switch(key="relay_bots", text="Боты", default=True,
                   subtext="Чаты с ботами", on_change=lambda v: self._opts_changed()),
            Divider(text="Настройки уходят юзерботу через «Избранное»; он применяет их и сразу стирает сообщение"),
            Text(text="Версия: %s" % __version__ + ((" (скачана %s, перезапусти Telegram)" % self._update_pending) if getattr(self, "_update_pending", None) else "")),
            Text(text="Группа: " + (str(t) if t else "не выбрана (напиши .ds set в нужной группе)")),
            Divider(text=("Обновление: " + upd["result"]) if upd.get("result") else "Обновления проверяются раз в час"),
        ]

    def _clear_cache(self):
        with self.lock:
            self.db.execute("DELETE FROM msgs")
            self.db.commit()
            self.to_delete = []
        try:
            for n in os.listdir(self.media_dir):
                os.remove(os.path.join(self.media_dir, n))
        except Exception:
            pass
        self._toast("Кэш очищен")

    # ----- ui -----
    def _toast(self, text, error=False):
        def _do():
            try:
                if error:
                    BulletinHelper.show_error(text)
                else:
                    BulletinHelper.show_info(text)
            except Exception:
                pass
        try:
            run_on_ui_thread(_do)
        except Exception:
            pass

    def _warn(self, text):
        if time.time() - self._warn_ts > 60:
            self._warn_ts = time.time()
            self._toast(text, error=True)

    def _dialog(self, title, text):
        def _do():
            try:
                from ui.alert import AlertDialogBuilder
                from client_utils import get_last_fragment
                act = get_last_fragment().getParentActivity()
                b = AlertDialogBuilder(act)
                b.set_title(title)
                b.set_message(text)
                b.set_positive_button("OK", lambda b_, w: b_.dismiss())
                b.show()
            except Exception:
                self._toast(text)
        try:
            run_on_ui_thread(_do)
        except Exception:
            self._toast(text)

    # ----- дамп классов в файл -----
    @staticmethod
    def _for_name(name):
        try:
            loader = jclass("org.telegram.messenger.ApplicationLoader").applicationContext.getClassLoader()
            return jclass("java.lang.Class").forName(name, False, loader)
        except Exception:
            return jclass("java.lang.Class").forName(name)

    def _dump_class(self, w, name, methods=False, filt=None):
        try:
            c = self._for_name(name)
            sup = c.getSuperclass()
            w("%s  extends %s" % (name, sup.getName() if sup is not None else "-"))
            fs = c.getDeclaredFields()
            for i in range(len(fs)):
                f = fs[i]
                w("    FIELD %s : %s" % (f.getName(), f.getType().getSimpleName()))
            if methods:
                ms = c.getDeclaredMethods()
                for i in range(len(ms)):
                    s = str(ms[i].toString())
                    if filt is None or filt(s):
                        w("    METHOD " + s)
        except Exception as e:
            w("!! %s: %s" % (name, e))

    def _save_dump(self, text):
        name = "deleted_saver_dump_%s.txt" % time.strftime("%Y%m%d_%H%M%S")
        data = text.encode("utf-8")
        try:
            ctx = jclass("org.telegram.messenger.ApplicationLoader").applicationContext
            cv = jclass("android.content.ContentValues")()
            cv.put("_display_name", name)
            cv.put("mime_type", "text/plain")
            cv.put("relative_path", "Download")
            res = ctx.getContentResolver()
            uri = res.insert(jclass("android.provider.MediaStore$Downloads").EXTERNAL_CONTENT_URI, cv)
            stream = res.openOutputStream(uri)
            stream.write(jarray(jbyte)(data))
            stream.close()
            return "Загрузки (Download) / " + name
        except Exception:
            _fail(traceback.format_exc())
        try:
            base = jclass("org.telegram.messenger.ApplicationLoader").applicationContext.getFilesDir().getAbsolutePath()
            p = os.path.join(str(base), name)
            with open(p, "wb") as f:
                f.write(data)
            return p
        except Exception:
            _fail(traceback.format_exc())
        return None

    def _full_dump(self):
        """Полный дамп всех классов приложения (кроме TLRPC): поля, конструкторы, методы -> .txt.gz в Загрузки."""
        ctx = jclass("org.telegram.messenger.ApplicationLoader").applicationContext
        names = set()
        info = ctx.getApplicationInfo()
        paths = [str(info.sourceDir)]
        try:
            sp = info.splitSourceDirs
            if sp is not None:
                for i in range(len(sp)):
                    paths.append(str(sp[i]))
        except Exception:
            pass
        DexFile = jclass("dalvik.system.DexFile")
        for pth in paths:
            try:
                df = DexFile(pth)
                en = df.entries()
                while en.hasMoreElements():
                    n = str(en.nextElement())
                    if (n.startswith("org.telegram.") or n.startswith("com.exteragram.")) \
                            and not n.startswith("org.telegram.tgnet.TLRPC$") \
                            and not n.startswith("org.telegram.tgnet.tl.") \
                            and "$$ExternalSyntheticLambda" not in n and "$$Lambda" not in n:
                        names.add(n)
                df.close()
            except Exception:
                _fail(traceback.format_exc())
        names = sorted(names)
        name = "deleted_saver_FULL_%s.txt.gz" % time.strftime("%Y%m%d_%H%M%S")
        out = None
        where = None
        try:
            cv = jclass("android.content.ContentValues")()
            cv.put("_display_name", name)
            cv.put("mime_type", "application/gzip")
            cv.put("relative_path", "Download")
            res = ctx.getContentResolver()
            uri = res.insert(jclass("android.provider.MediaStore$Downloads").EXTERNAL_CONTENT_URI, cv)
            out = res.openOutputStream(uri)
            where = "Загрузки (Download) / " + name
        except Exception:
            _fail(traceback.format_exc())
            where = os.path.join(str(ctx.getFilesDir().getAbsolutePath()), name)
            out = jclass("java.io.FileOutputStream")(where)
        gz = jclass("java.util.zip.GZIPOutputStream")(out, 65536)
        buf = []
        size = [0]

        def flush():
            if buf:
                data = ("\n".join(buf) + "\n").encode("utf-8", "replace")
                gz.write(jarray(jbyte)(data))
                buf.clear()

        def w(line):
            buf.append(line)
            if len(buf) >= 400:
                flush()
        w("Deleted Saver FULL dump, плагин v%s, %s, классов: %d" % (__version__, time.strftime("%Y-%m-%d %H:%M:%S"), len(names)))
        try:
            w("Telegram build: %s" % jclass("org.telegram.messenger.BuildVars").BUILD_VERSION_STRING)
        except Exception:
            pass
        done = 0
        for n in names:
            try:
                c = self._for_name(n)
            except BaseException as e:
                w("!! %s: %s" % (n, str(e)[:80]))
                continue
            try:
                sup = c.getSuperclass()
                w("")
                w("CLASS %s  extends %s" % (n, sup.getName() if sup is not None else "-"))
                try:
                    itf = c.getInterfaces()
                    if len(itf):
                        w("    IMPLEMENTS " + ", ".join(str(itf[i].getName()) for i in range(len(itf))))
                except BaseException:
                    pass
                for getter, tag in (("getDeclaredFields", "F"), ("getDeclaredConstructors", "C"), ("getDeclaredMethods", "M")):
                    try:
                        arr = getattr(c, getter)()
                        for i in range(len(arr)):
                            t = str(arr[i].toString())
                            if "lambda$" in t:
                                continue
                            w("    %s %s" % (tag, t))
                    except BaseException as e:
                        w("    !! %s: %s" % (tag, str(e)[:80]))
            except BaseException as e:
                w("!! %s: %s" % (n, str(e)[:80]))
            done += 1
        flush()
        gz.close()
        self._dialog("Полный дамп готов", "Классов: %d\nФайл: %s" % (done, where))

    def _dump(self, acc):
        _dex_index()
        names = sorted(set(_DEX_ALL))
        lines = []
        w = lines.append
        w("Deleted Saver dump, плагин v%s, %s" % (__version__, time.strftime("%Y-%m-%d %H:%M:%S")))
        for label, getter in (
            ("Telegram build", lambda: jclass("org.telegram.messenger.BuildVars").BUILD_VERSION_STRING),
            ("TL layer", lambda: jclass("org.telegram.tgnet.TLRPC").LAYER),
            ("Android SDK", lambda: jclass("android.os.Build$VERSION").SDK_INT),
        ):
            try:
                w("%s: %s" % (label, getter()))
            except Exception as e:
                w("%s: ? (%s)" % (label, e))
        w("Классов в списке (tgnet + messenger): %d" % len(names))
        w("")

        rx_forum = re.compile(r"forum|topic", re.I)
        rx_key = re.compile(r"(?:^|[$_.])sendMessage$|InputReplyToMessage$")
        tg = [n for n in names if n.startswith("org.telegram.tgnet")]
        cand = [n for n in tg if rx_forum.search(n) or rx_key.search(n)][:400]

        w("=== 1. FORUM / TOPIC / sendMessage: имена классов и их поля (%d) ===" % len(cand))
        for n in cand:
            self._dump_class(w, n)
        w("")

        w("=== 2. Методы контроллеров ===")
        self._dump_class(w, "org.telegram.ui.Cells.ChatMessageCell", methods=True,
                         filt=lambda s: "ime" in s and "MessageObject" in s)
        self._dump_class(w, "org.telegram.messenger.MessagesController", methods=True,
                         filt=lambda s: "deleteMessages" in s)
        self._dump_class(w, "org.telegram.messenger.TopicsController", methods=True)
        self._dump_class(
            w, "org.telegram.messenger.MessagesController", methods=True,
            filt=lambda s: ("opic" in s) or ("getInputPeer" in s) or ("getInputChannel" in s) or ("processUpdates" in s))
        self._dump_class(
            w, "org.telegram.tgnet.ConnectionsManager", methods=True, filt=lambda s: "sendRequest" in s)
        self._dump_class(
            w, "org.telegram.tgnet.RequestDelegate", methods=True)
        w("")

        w("=== 3. ВСЕ классы org.telegram.tgnet и org.telegram.messenger (%d) ===" % len(names))
        for n in names:
            w(n)

        text = "\n".join(lines)
        path = self._save_dump(text)
        head = "\n".join(c.split(".")[-1] for c in cand[:10])
        if path:
            self._dialog("Дамп сохранён", "%s\n\nРазмер: %d КБ\nforum/topic-классов: %d\n\nПервые:\n%s" % (
                path, len(text) // 1024, len(cand), head))
        else:
            self._dialog("Дамп не сохранён", "Не удалось записать файл. Ошибка: %s" % (STATE["last_error"] or "?"))

    def _show_classes(self):
        lines = []
        for n in ("TL_messages_createForumTopic", "TL_messages_editForumTopic", "TL_messages_getForumTopics",
                  "TL_messages_sendMessage", "TL_inputReplyToMessage"):
            try:
                lines.append("%s → %s" % (n, str(_tl(n))))
            except Exception as e:
                lines.append("%s → НЕТ" % n)
        lines.append("Индекс dex: %d классов" % len(_dex_index()))
        self._dialog("TL-классы", "\n".join(lines))

    def _run_test(self, acc, dialog):
        target = self._target()
        if not target:
            self._toast("Сначала напиши .ds set в группе назначения", True)
            return
        STATE["last_error"] = ""
        topic = self._ensure_topic(acc, dialog, target)
        if not topic:
            self._toast("Тест: тема не создана. " + (STATE["last_error"] or "см. .ds status"), True)
            return
        err = self._send(acc, target, topic, "✅ Deleted Saver: тест отправки")
        if err:
            self._toast("Тест: ошибка отправки: %s" % err, True)
        else:
            self._toast("Тест: отправлено, смотри тему «%s»" % self._title(acc, dialog))

    # ----- commands -----
    def on_send_message_hook(self, account, params):
        try:
            msg = getattr(params, "message", None)
            if not isinstance(msg, str) or not msg.startswith(".ds"):
                return HookResult()
            parts = msg.strip().split()
            if parts[0] != ".ds":
                return HookResult()
            # просто ".ds" без слов, без лишнего — сразу окно настроек (легче всего запомнить и напечатать);
            # полный список команд — отдельно по ".ds help"
            cmd = parts[1].lower() if len(parts) > 1 else "settings"
            dialog = int(params.peer)
            self._command(int(account), dialog, cmd, parts)
            return HookResult(strategy=HookStrategy.CANCEL)
        except Exception:
            _fail(traceback.format_exc())
            return HookResult()

    def _command(self, acc, dialog, cmd, parts=()):
        mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
        if cmd == "set":
            if dialog > 0:
                self._toast("Нужна группа, а не личный чат", True)
                return
            chat = mc.getChat(-dialog)
            if chat is None or not getattr(chat, "forum", False):
                self._toast("В этой группе не включены темы (Forum)", True)
                return
            self.set_setting("target", str(dialog))
            try:
                self.set_setting("target_hash", str(int(chat.access_hash)))
            except Exception:
                pass
            # плагин работает только с аккаунтом, в котором выполнена .ds set
            self.set_setting("account", str(acc))
            with self.lock:
                self.db.execute("DELETE FROM msgs WHERE acc<>?", (acc,))
                self.db.execute("DELETE FROM topics WHERE acc<>?", (acc,))
                self.db.commit()
            self._toast("Группа выбрана: %s. Плагин работает только с этим аккаунтом" % getattr(chat, "title", dialog))
        elif cmd == "update":
            fn = globals().get("_ds_update_now")
            if fn is None:
                self._toast("Автообновление недоступно (плагин запущен без загрузчика)", error=True)
            else:
                self._toast("Проверяю обновление…")

                def _do_update():
                    res = fn() or "Готово"
                    self._toast(res)
                    # fn() только скачивает файл в кэш; раньше плашка после .ds update не появлялась
                    # сразу, а ждала следующего тика _relay_loop (до 5 минут) — досаждало при тестах
                    self._check_update_pending()
                threading.Thread(target=_do_update, daemon=True).start()
        elif cmd == "devices":
            def _dv():
                try:
                    self._relay_hb()
                    self._dialog("Устройства", self._devices_text())
                except Exception as e:
                    self._toast("Устройства: %s" % str(e)[:120], error=True)
            threading.Thread(target=_dv, daemon=True).start()
        elif cmd == "relay":
            if not _relay_cfg():
                self._toast("Воркер не настроен (нет RELAY_URL/TOKEN/KEY в загрузчике)", error=True)
            else:
                def _go():
                    try:
                        n = self._relay_pull(force_all=True)
                        with self.lock:
                            c = self.db.execute("SELECT COUNT(*) c FROM remote").fetchone()["c"]
                        self._toast("Воркер: ответил, новых %d, всего в таблице %d" % (n, c))
                    except Exception as e:
                        self._toast("Воркер: %s" % str(e)[:120], error=True)
                self._toast("Проверяю воркер…")
                threading.Thread(target=_go, daemon=True).start()
        elif cmd == "status":
            t = self._target()
            with self.lock:
                n = self.db.execute("SELECT COUNT(*) c FROM msgs").fetchone()["c"]
                k = self.db.execute("SELECT COUNT(*) c FROM topics").fetchone()["c"]
                ec = self.db.execute("SELECT COUNT(*) c FROM edits").fetchone()["c"]
            self._dialog("Deleted Saver %s" % __version__, (
                "Группа: %s\nАккаунт плагина: %s (текущий: %d)\nВключён: %s\n"
                "Хуков уведомлений: %d, удаления: %d, обновлений: %d, времени: %d, push: %d, пузырь: %s\n"
                "Оставлено в чатах (как в Ayu): %d, правок в истории: %d, пункт меню: %s\n"
                "Событий поймано: %d\nВ кэше: %d (записано: %d)\n"
                "Удалений замечено: %d\nОтправлено: %d\nМедиа: задач %d, скачано %d, ошибок %d, отправлено %d\n"
                "Последний пропуск медиа: %s\nМетоды времени: %s\nВоркер: %s\nПоследняя ошибка: %s") % (
                self._title(acc, t) if t else "не выбрана", self._account(), acc,
                "да" if self.get_setting("enabled", True) else "нет",
                STATE["hooks_nc"], STATE["hooks_del"], STATE["hooks_upd"], STATE["hooks_time"], STATE["hooks_push"], STATE["hooks_bubble"], len(self.kept), ec,
                "да" if STATE["menu"] else "нет",
                STATE["seen"], n, STATE["cached"],
                STATE["dels"], STATE["sent"], STATE["media_jobs"], STATE["media_ok"], STATE["media_fail"],
                STATE["media_sent"], STATE["media_skip"] or "нет", STATE["time_methods"] or "нет",
                self._relay_info(), STATE["last_error"] or "нет"))
        elif cmd == "ignore":
            s = self._ignored()
            if dialog in s:
                s.discard(dialog)
                self._toast("Чат больше не игнорируется")
            else:
                s.add(dialog)
                self._toast("Чат игнорируется")
            self._set_ignored(s)
        elif cmd == "ignored":
            s = self._ignored()
            self._toast("Игнор: " + (", ".join(self._title(acc, d) for d in s) if s else "пусто"))
        elif cmd == "sync":
            self.q.put(("rename", acc))
            self._toast("Проверяю названия тем…")
        elif cmd == "test":
            self._toast("Тест: создаю тему и шлю сообщение…")
            self.q.put(("test", acc, dialog))
        elif cmd == "full":
            self._toast("Полный дамп запущен, это займёт 1–3 минуты. Не закрывай приложение")
            self.q.put(("full",))
        elif cmd == "dump":
            self._toast("Собираю дамп классов, подожди несколько секунд…")
            self.q.put(("dump", acc))
        elif cmd in ("media", "log"):
            lines = []
            try:
                with open(self._log_path(), "r", encoding="utf-8") as f:
                    lines = [x.rstrip("\n") for x in f.readlines()[-40:]]
            except Exception:
                lines = list(self.mlog)
            self._dialog("Журнал событий (переживает перезапуск)", "\n".join(lines) or "пусто: событий не было")
        elif cmd == "classes":
            self._toast("Ищу TL-классы…")
            self.q.put(("classes",))
        elif cmd == "clear":
            self._clear_cache()
        elif cmd == "purge":
            # .ds purge <id чата> [ДД.ММ ]ЧЧ:ММ[:СС] [ДД.ММ ]ЧЧ:ММ[:СС] — стереть записи чата за промежуток (по времени сообщения):
            # и локально, и на воркере. Дата необязательна (по умолчанию сегодня).
            try:
                chat = int(parts[2])
                if len(parts) == 3:
                    self._purge_chat(chat)  # .ds purge <id> — стереть чат целиком
                    return
                found = re.findall(r"(?:(\d{1,2})\.(\d{1,2})\s+)?(\d{1,2}):(\d{2})(?::(\d{2}))?", " ".join(parts[3:]))
                if len(found) != 2:
                    raise ValueError("нужны два времени")
                lt = time.localtime()

                def _t(g):
                    d, mo, h, mi, sec = g
                    return int(time.mktime((lt.tm_year, int(mo) if mo else lt.tm_mon, int(d) if d else lt.tm_mday,
                                            int(h), int(mi), int(sec or 0), 0, 0, -1)))
                a, b = _t(found[0]), _t(found[1])
                with self.lock:
                    n = self.db.execute("DELETE FROM remote WHERE chat=? AND ts BETWEEN ? AND ?", (chat, a, b)).rowcount
                    self.db.commit()
                w = "воркер не настроен"
                cfg = _relay_cfg()
                if cfg:
                    try:
                        w = "на воркере: %s" % json.loads(_relay_post(cfg[0] + "/purge", cfg[1], {"chat": chat, "from": a, "to": b})).get("n")
                    except Exception as e:
                        w = "воркер: %s" % str(e)[:60]
                self._toast("Стёрто локально: %d, %s. Переоткрой чат" % (n, w))
            except Exception:
                self._toast(".ds purge <id чата> — стереть чат целиком; .ds purge <id чата> [ДД.ММ ]ЧЧ:ММ[:СС] [ДД.ММ ]ЧЧ:ММ[:СС] — за промежуток", error=True)
        elif cmd == "sweep":
            try:
                hrs = float(parts[2]) if len(parts) > 2 else None
            except Exception:
                hrs = None
            threading.Thread(target=lambda: self._toast(self._buf_sweep_report(hrs)), daemon=True).start()
        elif cmd == "clear-edits":
            # .ds clear-edits [id чата] — скрыть историю правок («История» по долгому нажатию) до текущего
            # момента: всю, либо только для одного чата. Чистит локальную таблицу edits И ставит порог
            # в meta (edits_cleared_all / edits_cleared_<chat>), чтобы «История» для личных чатов с воркером
            # (где правки тянутся из записи юзербота, а не из локальной БД) тоже перестала их показывать.
            # Саму запись на воркере физически не трогает — там зашифрованный блоб, править его отсюда нечем;
            # новые правки после этого момента снова будут видны как обычно.
            try:
                now = int(time.time())
                if len(parts) > 2:
                    chat = int(parts[2])
                    with self.lock:
                        n = self.db.execute("DELETE FROM edits WHERE dialog=?", (chat,)).rowcount
                        self.db.execute(
                            "INSERT INTO meta(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
                            ("edits_cleared_%d" % chat, str(now)))
                        self.db.commit()
                    self._toast("История правок чата %d скрыта по %s: %d запис(ь/и/ей) стёрто локально, "
                                "старые правки на воркере больше не показываются" % (chat, _fmt_time(now), n))
                else:
                    with self.lock:
                        n = self.db.execute("DELETE FROM edits").rowcount
                        self.db.execute(
                            "INSERT INTO meta(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
                            ("edits_cleared_all", str(now)))
                        self.db.commit()
                    self._toast("История правок скрыта по %s везде: %d запис(ь/и/ей) стёрто локально, "
                                "старые правки на воркере больше не показываются" % (_fmt_time(now), n))
            except Exception:
                _fail(traceback.format_exc())
                self._toast(".ds clear-edits [id чата] — скрыть историю правок до текущего момента: всю или для одного чата", error=True)
        elif cmd == "test-dialog":
            # .ds test-dialog — показать диалог подтверждения перезапуска прямо сейчас, не дожидаясь
            # реального обновления, чтобы быстро проверить, как он выглядит (жмёшь «Отмена», если не
            # хочешь реально перезапускать Telegram).
            from client_utils import get_last_fragment
            self._confirm_restart(get_last_fragment(), ver=self._update_pending or __version__)
        elif cmd == "settings":
            # .ds (без слов) или .ds settings — окно с настройками вместо похода в Настройки → Плагины →
            # Deleted Saver. Нажатие на пункт сразу меняет значение и переоткрывает то же окно с новым
            # состоянием (кроме цвета — там открывается отдельный пикер).
            self._open_settings()
        else:
            self._toast(".ds (без слов) — окно настроек | help | set | status | log | test | dump | full | classes | ignore | ignored | sync | clear | update | relay | devices | purge | sweep | clear-edits")

    # ----- notification hook (UI thread; быстро!) -----
    def _on_notification(self, param):
        args = param.args
        nid = int(args[0])
        if nid not in (self.ID_NEW, self.ID_DELETED, self.ID_REPLACE, self.ID_LOAD, self.ID_IFACE, self.ID_RECV):
            return
        STATE["seen"] += 1
        if not self.get_setting("enabled", True):
            return
        acc = _get_field(param.thisObject, "currentAccount")
        if acc is None or int(acc) < 0:
            return
        acc = int(acc)
        bound = self._account()
        if bound is not None and acc != bound:
            return
        arr = args[1]
        n = len(arr) if arr is not None else 0

        if nid == self.ID_NEW and n >= 2:
            if n > 2 and arr[2] is True:
                return
            tgt = self._target()
            for mo in _jlist(arr[1]):
                try:
                    txt = mo.messageOwner.message
                    if txt and str(txt).startswith(CONFIG_PREFIX) and not _relay_cfg():
                        threading.Thread(target=self._relay_accept, args=(acc, int(mo.getId()), str(txt)),
                                         daemon=True).start()
                        continue
                except Exception:
                    pass
                self._buf_seen_copy(acc, mo, tgt)
                rec = self._extract(acc, mo, True)
                if rec and rec["dialog"] != tgt:  # свои пересылки в группе назначения не кэшируем
                    self.q.put(("new", rec))
                    if rec["kind"] in BUFFER_KINDS and self._is_buf_chat(acc, rec["dialog"]):
                        if rec["out"] and int(rec["mid"]) < 0:
                            # моё сообщение ещё не отправлено (временный id): пересылаем после messageReceivedByServer
                            self.buf_own[int(rec["mid"])] = int(rec["dialog"])
                            self._mlog("буфер: жду отправки моего %s (врем. #%s)" % (rec["kind"], rec["mid"]))
                        else:
                            self._mlog("буфер: %s #%s сразу" % (rec["kind"], rec["mid"]))
                            threading.Thread(target=self._buf_forward, args=(acc, rec, mo), daemon=True).start()
        elif nid == self.ID_LOAD and n >= 3 and arr[2] is not None and hasattr(arr[2], "size"):
            for mo in _jlist(arr[2]):
                rec = self._extract(acc, mo)
                if rec:
                    self.q.put(("load", rec))
        elif nid == self.ID_REPLACE and n >= 2:
            for mo in _jlist(arr[1]):
                rec = self._extract(acc, mo)
                if rec:
                    self.q.put(("edit", rec))
        elif nid == self.ID_DELETED and n >= 1:
            if n > 2 and arr[2] is True:
                return
            ids = [int(x) for x in _jlist(arr[0])]
            chan = int(arr[1]) if n > 1 and arr[1] is not None else 0
            self.q.put(("del", acc, chan, ids))
        elif nid == self.ID_RECV and n >= 4:
            # моё сообщение получило настоящий id (до этого жило под временным)
            chan = 0
            try:
                m = arr[2]
                if m is not None and m.peer_id is not None:
                    chan = int(m.peer_id.channel_id)
            except Exception:
                pass
            self.q.put(("rekey", acc, chan, int(arr[0]), int(arr[1])))
            if int(arr[0]) in self.buf_temp:
                self.q.put(("bufrecv", acc, int(arr[0]), int(arr[1]), arr[2]))
            if int(arr[0]) in self.buf_own:
                self.q.put(("bufown", acc, self.buf_own.pop(int(arr[0])), arr[2], int(arr[1])))
        elif nid == self.ID_IFACE and n >= 1:
            try:
                if int(arr[0]) & self.NAME_MASK:
                    self.q.put(("rename", acc))
            except Exception:
                pass

    @staticmethod
    def _media_kind(mo):
        """photo / voice / round / video / file / '' — что умеем сохранять файлом."""
        try:
            if mo.messageOwner.media is None:
                return ""
            if mo.isVoice():
                return "voice"
            if mo.isRoundVideo():
                return "round"
            if mo.isSticker() or mo.isGif():
                return ""
            if mo.isPhoto():
                return "photo"
            if mo.isVideo():
                return "video"
            if mo.getDocument() is not None:
                return "file"
        except Exception:
            pass
        return ""

    @staticmethod
    def _doc_blob(doc):
        """TL_document -> bytes (для повторной загрузки с теми же атрибутами: длительность, волна, кружок)."""
        if doc is None:
            return None
        SD = jclass("org.telegram.tgnet.SerializedData")
        try:
            sd = SD()
        except Exception:
            sd = SD(4096)
        doc.serializeToStream(sd)
        return bytes(b & 0xFF for b in sd.toByteArray())

    def _extract(self, acc, mo, want_media=False):
        try:
            o = mo.messageOwner
            if o is None or o.action is not None:
                return None
            if o.message and str(o.message).startswith(SERVICE_PREFIXES):
                return None  # DS-CONFIG / DS-SETTINGS: служебное, не сохраняем и не пересылаем
            mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
            dialog = int(mo.getDialogId())
            peer = o.peer_id
            chan = int(peer.channel_id) if peer is not None else 0
            sender_id, sender = 0, ""
            f = o.from_id
            if f is not None:
                if int(f.user_id):
                    sender_id = int(f.user_id)
                    sender = self._user_name(mc.getUser(sender_id))
                elif int(f.channel_id):
                    sender_id = -int(f.channel_id)
                    ch = mc.getChat(int(f.channel_id))
                    sender = str(ch.title) if ch is not None else ""
                elif int(f.chat_id):
                    sender_id = -int(f.chat_id)
                    ch = mc.getChat(int(f.chat_id))
                    sender = str(ch.title) if ch is not None else ""
            elif dialog > 0:
                sender_id = dialog
                sender = self._user_name(mc.getUser(dialog))
            rec = {
                "acc": acc, "chan": chan, "mid": int(o.id), "dialog": dialog,
                "sender_id": sender_id, "sender": sender,
                "text": str(o.message or ""), "media": self._media_desc(mo),
                "date": int(o.date), "edit_date": int(o.edit_date or 0), "out": 1 if o.out else 0,
                "kind": "", "doc": None, "size": 0, "mo": None,
            }
            if want_media:
                kind = self._media_kind(mo)
                rec["kind"] = kind
                if kind:
                    rec["mo"] = mo
                    d = mo.getDocument()
                    if d is not None:
                        rec["size"] = int(d.size)
                    if kind != "photo":
                        try:
                            rec["doc"] = self._doc_blob(d)
                        except Exception:
                            _fail(traceback.format_exc())
            return rec
        except Exception:
            _fail(traceback.format_exc())
            return None

    @staticmethod
    def _user_name(u):
        if u is None:
            return ""
        try:
            name = str(jclass("org.telegram.messenger.UserObject").getUserName(u))
        except Exception:
            name = str(getattr(u, "first_name", "") or "")
        un = getattr(u, "username", None)
        if un:
            name += " (@%s)" % un
        return name

    @staticmethod
    def _media_desc(mo):
        o = mo.messageOwner
        if o.media is None:
            return ""
        try:
            if mo.isVoice():
                return "🎤 Голосовое"
            if mo.isRoundVideo():
                return "⭕ Видеосообщение"
            if mo.isSticker():
                return "🙂 Стикер"
            if mo.isGif():
                return "GIF"
            if mo.isVideo():
                return "🎬 Видео"
            if mo.isMusic():
                return "🎵 Музыка"
            if mo.isPhoto():
                return "📷 Фото"
        except Exception:
            pass
        name = str(o.media.getClass().getSimpleName())
        if "WebPage" in name:
            return ""
        if "Photo" in name:
            return "📷 Фото"
        if "Document" in name:
            return "📎 Файл"
        if "Geo" in name or "Venue" in name:
            return "📍 Геопозиция"
        if "Contact" in name:
            return "👤 Контакт"
        if "Poll" in name:
            return "📊 Опрос"
        return "📎 Вложение"

    # ───────────── БУФЕР: пересылка в General сразу, перенос в тему при удалении ─────────────
    def _is_buf_chat(self, acc, dialog):
        if not BUFFER_CHATS:
            return False
        title = None
        for x in BUFFER_CHATS:
            if isinstance(x, int):
                if int(dialog) == x:
                    return True
            else:
                if title is None:
                    title = str(self._title(acc, dialog)).lower()
                if str(x).lower().lstrip("@") in title:
                    return True
        return False

    def _buf_seen_copy(self, acc, mo, tgt):
        """Ловим временную копию собственной пересылки в группе назначения."""
        try:
            w = self.buf_wait
            if not w or not tgt or time.time() - w[3] > 12:
                return
            if int(mo.getDialogId()) != int(tgt) or not mo.messageOwner.out:
                return
            if mo.messageOwner.fwd_from is None:
                self._mlog("буфер: в General пришло моё сообщение без fwd_from (#%s) — считаю копией" % mo.getId())
            self.buf_temp[int(mo.getId())] = (w[0], w[1], w[2])
            self.buf_wait = None
            self.buf_event.set()
        except Exception:
            _fail(traceback.format_exc())

    def _buf_forward(self, acc, rec, mo):
        tgt = self._target()
        if not tgt or not self.get_setting("enabled", True) or rec["dialog"] == tgt:
            return
        if not _relay_claim("b:%d:%d" % (rec["chan"], rec["mid"])):
            self._mlog("буфер: копию #%s уже делает другое устройство" % rec["mid"])
            return
        with self.buf_lock:
            try:
                self._ensure_chat(acc, tgt)
                lst = jclass("java.util.ArrayList")()
                lst.add(mo)
                self.buf_event.clear()
                self.buf_wait = (acc, rec["chan"], rec["mid"], time.time())
                SMH = jclass("org.telegram.messenger.SendMessagesHelper").getInstance(acc)
                SMH.sendMessage(lst, int(tgt), False, False, True, 0, None, -1, 0)
                if not self.buf_event.wait(10):
                    self.buf_wait = None
                    self._mlog("буфер: копия не появилась (%s #%s) — пересылка запрещена?" % (rec["kind"], rec["mid"]))
                else:
                    self._mlog("буфер: %s #%s ушло в General" % (rec["kind"], rec["mid"]))
            except Exception:
                self.buf_wait = None
                _fail(traceback.format_exc())

    def _buf_recv(self, acc, old, new, msg):
        key = self.buf_temp.pop(old, None)
        if key is None:
            return
        _acc, chan, mid = key
        try:
            copy = jclass("org.telegram.messenger.MessageObject")(int(acc), msg, False, False)
            self.buf_mo[(acc, chan, mid)] = copy
        except Exception:
            _fail(traceback.format_exc())
        with self.lock:
            row = self.db.execute("SELECT dialog FROM msgs WHERE acc=? AND chan=? AND mid=?", (acc, chan, mid)).fetchone()
            self.db.execute(
                "INSERT OR REPLACE INTO buf(acc, chan, mid, dialog, copy_id, ts) VALUES(?,?,?,?,?,?)",
                (acc, chan, mid, int(row["dialog"]) if row else 0, int(new), int(time.time())))
            self.db.commit()
        self._mlog("буфер: копия #%d сохранена для #%d" % (new, mid))

    def _buf_own_sent(self, acc, dialog, msg, new_id=0):
        try:
            if msg is None:
                self._mlog("буфер: messageReceivedByServer без сообщения")
                return
            try:
                if new_id and int(msg.id) != int(new_id):
                    self._mlog("буфер: id в сообщении %s, настоящий %s — исправляю" % (int(msg.id), int(new_id)))
                    msg.id = int(new_id)
            except Exception:
                pass
            try:
                if not int(msg.dialog_id):
                    msg.dialog_id = int(dialog)
            except Exception:
                pass
            mo = jclass("org.telegram.messenger.MessageObject")(int(acc), msg, False, False)
            rec = self._extract(acc, mo, True)
            self._mlog("буфер: моё сообщение отправлено, пересылаю (%s #%s)" % (rec["kind"] if rec else "?", rec["mid"] if rec else "?"))
            if rec and rec["kind"] in BUFFER_KINDS:
                threading.Thread(target=self._buf_forward, args=(acc, rec, mo), daemon=True).start()
        except Exception:
            _fail(traceback.format_exc())

    def _buf_has(self, acc, chan, mid):
        with self.lock:
            return self.db.execute("SELECT 1 FROM buf WHERE acc=? AND chan=? AND mid=?", (acc, chan, mid)).fetchone() is not None

    def _buf_pop(self, acc, chan, mid):
        with self.lock:
            r = self.db.execute("SELECT * FROM buf WHERE acc=? AND chan=? AND mid=?", (acc, chan, mid)).fetchone()
            if r is not None:
                self.db.execute("DELETE FROM buf WHERE acc=? AND chan=? AND mid=?", (acc, chan, mid))
                self.db.commit()
        return r

    def _buf_delete_copy(self, acc, copy_id):
        tgt = self._target()
        if not tgt or not copy_id:
            return
        try:
            ids = jclass("java.util.ArrayList")()
            ids.add(jint(int(copy_id)))
            mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
            mc.deleteMessages(ids, None, None, int(tgt), 0, True, 0)
        except Exception:
            _fail(traceback.format_exc())

    def _buf_move(self, acc, row, buf, block):
        """Пересылает копию из General в тему чата (с подписью-заголовком) и стирает её из General."""
        tgt = self._target()
        try:
            copy = self.buf_mo.pop((acc, row["chan"], row["mid"]), None)
            if copy is None:
                self._mlog("буфер: копии нет в памяти (перезапуск?) — иду обычным путём")
                self._buf_delete_copy(acc, buf["copy_id"])
                return False
            self._ensure_chat(acc, tgt)
            topic = self._ensure_topic(acc, row["dialog"], tgt)
            if not topic:
                return False
            if not self._topic_alive(acc, tgt, topic):
                self._forget_topic(acc, row["dialog"], tgt)
                topic = self._ensure_topic(acc, row["dialog"], tgt)
                if not topic:
                    return False
            for chunk in _chunks(block):
                if self._send(acc, tgt, topic, chunk):
                    break
            lst = jclass("java.util.ArrayList")()
            lst.add(copy)
            root = self._topic_root(acc, tgt, topic)
            jclass("org.telegram.messenger.SendMessagesHelper").getInstance(acc).sendMessage(
                lst, int(tgt), False, False, True, 0, root, -1, 0)
            STATE["media_sent"] += 1
            self._mlog("буфер: #%s перенесено в тему %s" % (row["mid"], topic))
            time.sleep(2)  # даём пересылке уйти, потом чистим General
            self._buf_delete_copy(acc, buf["copy_id"])
            return True
        except Exception:
            _fail(traceback.format_exc())
            return False

    def _purge_chat(self, chat):
        """Стирает чат целиком: кэш сообщений, правки, «сохранённые» пометки, буфер, записи воркера (локально и на воркере).
        Темы в «Удалёнках» остаются: это только привязка чат -> тема."""
        def _run():
            try:
                with self.lock:
                    c = self.db
                    n_r = c.execute("DELETE FROM remote WHERE chat=?", (chat,)).rowcount
                    n_m = c.execute("DELETE FROM msgs WHERE dialog=?", (chat,)).rowcount
                    c.execute("DELETE FROM edits WHERE dialog=?", (chat,))
                    c.execute("DELETE FROM kept WHERE dialog=?", (chat,))
                    c.execute("DELETE FROM buf WHERE dialog=?", (chat,))
                    c.commit()
                    self.kept = set((r["acc"], r["mid"]) for r in c.execute("SELECT acc, mid FROM kept").fetchall())
                    self.kept_remote = set(k for k in self.kept_remote if k[1] != chat)
                w = "воркер не настроен"
                cfg = _relay_cfg()
                if cfg:
                    try:
                        w = "на воркере: %s" % json.loads(_relay_post(
                            cfg[0] + "/purge", cfg[1], {"chat": chat, "from": 1, "to": 4102444800})).get("n")
                    except Exception as e:
                        w = "воркер: %s" % str(e)[:60]
                self._mlog("purge чата %d: remote %d, msgs %d, %s" % (chat, n_r, n_m, w))
                self._toast("Чат %d стёрт: локально %d + %d, %s. Переоткрой чат" % (chat, n_r, n_m, w))
            except Exception:
                _fail(traceback.format_exc())
                self._toast("purge: ошибка, см. .ds log", error=True)
        threading.Thread(target=_run, daemon=True).start()

    def _buf_sweep_report(self, hours=None):
        h = BUFFER_TTL_H if hours is None else hours
        with self.lock:
            total = self.db.execute("SELECT COUNT(*) c FROM buf").fetchone()["c"]
        n = self._buf_sweep(h)
        return "Буфер: в базе было %d, старше %s ч стёрто %d" % (total, h, n)

    def _buf_sweep(self, hours=None):
        cutoff = int(time.time()) - (BUFFER_TTL_H if hours is None else hours) * 3600
        with self.lock:
            old = self.db.execute("SELECT * FROM buf WHERE ts<?", (cutoff,)).fetchall()
            self.db.execute("DELETE FROM buf WHERE ts<?", (cutoff,))
            self.db.commit()
        for r in old:
            self.buf_mo.pop((r["acc"], r["chan"], r["mid"]), None)
            self._buf_delete_copy(r["acc"], r["copy_id"])
        if old:
            self._mlog("буфер: стёрто копий старше %s ч: %d" % (BUFFER_TTL_H if hours is None else hours, len(old)))
        return len(old)

    # ───────────── worker thread ─────────────
    def _worker(self):
        while True:
            job = self.q.get()
            if job is None:
                break
            try:
                k = job[0]
                if k == "rekey":
                    self._rekey(job[1], job[2], job[3], job[4])
                elif k == "bufrecv":
                    self._buf_recv(job[1], job[2], job[3], job[4])
                elif k == "bufown":
                    self._buf_own_sent(job[1], job[2], job[3], job[4] if len(job) > 4 else 0)
                elif k == "new":
                    self._store(job[1], True)
                    if job[1].get("mo") is not None:
                        STATE["media_jobs"] += 1
                        self._mlog("в очереди %s #%s" % (job[1]["kind"], job[1]["mid"]))
                        self.mq.put((job[1], job[1]["mo"]))  # скачивание — в отдельном потоке
                elif k == "load":
                    self._store(job[1], False)
                elif k == "edit":
                    self._on_edit(job[1])
                elif k == "del":
                    self._on_delete(job[1], job[2], job[3])
                elif k == "rename":
                    self._rename_scan(job[1])
                elif k == "test":
                    self._run_test(job[1], job[2])
                elif k == "classes":
                    self._show_classes()
                elif k == "dump":
                    self._dump(job[1])
                elif k == "full":
                    self._full_dump()
            except Exception:
                _fail(traceback.format_exc())

    # ----- db -----
    def _store(self, r, replace):
        with self.lock:
            cur = self.db.execute(
                "INSERT OR IGNORE INTO msgs(acc,chan,mid,dialog,sender_id,sender,text,media,date,edit_date,out,kind,doc) "
                "VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (r["acc"], r["chan"], r["mid"], r["dialog"], r["sender_id"], r["sender"],
                 r["text"], r["media"], r["date"], r["edit_date"], r["out"], r.get("kind") or "", r.get("doc")))
            if replace and cur.rowcount == 0:
                # запись уже есть: обновляем текст, но не трогаем kind/doc/media_path (скачанный файл)
                self.db.execute(
                    "UPDATE msgs SET dialog=?, sender_id=?, sender=?, text=?, media=?, date=?, edit_date=?, out=? "
                    "WHERE acc=? AND chan=? AND mid=?",
                    (r["dialog"], r["sender_id"], r["sender"], r["text"], r["media"], r["date"],
                     r["edit_date"], r["out"], r["acc"], r["chan"], r["mid"]))
            self._insert_count += 1
            STATE["cached"] += 1
            if self._insert_count % 500 == 0:
                self.db.execute(
                    "DELETE FROM msgs WHERE rowid <= (SELECT MAX(rowid) FROM msgs) - ?", (CACHE_LIMIT,))
                self.db.execute(
                    "DELETE FROM edits WHERE rowid <= (SELECT MAX(rowid) FROM edits) - ?", (EDITS_LIMIT,))
            self.db.commit()

    # ----- история правок + пункт «История» в меню сообщения -----
    def _record_edit(self, rec, old):
        with self.lock:
            self.db.execute(
                "INSERT INTO edits(acc,chan,mid,dialog,ts,old,new) VALUES(?,?,?,?,?,?,?)",
                (rec["acc"], rec["chan"], rec["mid"], rec["dialog"],
                 rec["edit_date"] or int(time.time()), old, rec["text"]))
            self.db.commit()

    def _add_history_item(self):
        try:
            from base_plugin import MenuItemData, MenuItemType
            kw = dict(
                menu_type=MenuItemType.MESSAGE_CONTEXT_MENU,
                text="История",
                icon="msg_log",  # планшет с зажимом
                on_click=self._on_history_click,
                priority=5,
            )
            if not self.get_setting("hist_always", False):
                kw["condition"] = "message != null && message.messageOwner != null && message.messageOwner.edit_date != 0"
            self.add_menu_item(MenuItemData(**kw))
            STATE["menu"] = 1
        except Exception:
            _fail(traceback.format_exc())

    def _edits_cutoff(self, chat):
        """Момент последнего «.ds clear-edits»: правки с ts <= этого порога в «Истории» больше не показываем
        (ни локальные, ни те, что хранит юзербот на воркере — физически их не трогаем, только скрываем)."""
        try:
            with self.lock:
                rows = self.db.execute(
                    "SELECT v FROM meta WHERE k IN ('edits_cleared_all', ?)",
                    ("edits_cleared_%d" % chat,)).fetchall()
            vals = [int(r["v"]) for r in rows if r["v"]]
            return max(vals) if vals else 0
        except Exception:
            return 0

    def _on_history_click(self, context):
        try:
            mo = context.get("message")
            if mo is None:
                return
            acc = context.get("account")
            acc = int(acc) if acc is not None else int(self._account() or 0)
            chan = 0
            try:
                p = mo.messageOwner.peer_id
                chan = int(p.channel_id) if p is not None else 0
            except Exception:
                pass
            mid = int(mo.getId())
            dialog = int(mo.getDialogId())
            cutoff = self._edits_cutoff(dialog)
            with self.lock:
                rows = self.db.execute(
                    "SELECT ts, old, new FROM edits WHERE acc=? AND chan=? AND mid=? AND ts>? ORDER BY ts, rowid",
                    (acc, chan, mid, cutoff)).fetchall()
            if dialog > 0 and _relay_cfg():
                # у юзербота история правок полнее: он видит и то, что случилось, пока Telegram был закрыт
                threading.Thread(target=self._history_remote, args=(dialog, mid, mo, rows, cutoff), daemon=True).start()
                return
            if not rows:
                self._toast("Истории правок нет: плагин не видел исходный текст", True)
                return
            first = rows[0]
            parts = ["Оригинал · %s\n%s" % (
                _fmt_time(mo.messageOwner.date), first["old"] if first["old"] is not None else "(оригинал неизвестен)")]
            for i, r in enumerate(rows, 1):
                parts.append("Правка %d · %s\n%s" % (i, _fmt_time(r["ts"]), r["new"] if r["new"] else "(пусто)"))
            self._dialog("История сообщения", "\n\n".join(parts))
        except Exception:
            _fail(traceback.format_exc())

    def _history_remote(self, dialog, mid, mo, rows, cutoff=0):
        """«История» с воркера: юзербот хранит предыдущие версии текста вместе с сообщением."""
        try:
            url, token, key = _relay_cfg()
            body = json.loads(_relay_get("%s/get?chat=%d&mid=%d" % (url, dialog, mid), token))
            d = _relay_decrypt(key, body["data"]) if body.get("data") else None
        except Exception as e:
            self._mlog("история с воркера: %s" % str(e)[:80])
            d = None
        if d is not None and d.get("edits"):
            ed = [e for e in d["edits"] if int(e.get("ts") or 0) > cutoff]
            if ed:
                parts = ["Оригинал · %s\n%s" % (_fmt_time(d.get("date") or mo.messageOwner.date), ed[0].get("old") or "(пусто)")]
                for i, e in enumerate(ed, 1):
                    new = ed[i].get("old") if i < len(ed) else d.get("text")
                    parts.append("Правка %d · %s\n%s" % (i, _fmt_time(e.get("ts")), new or "(пусто)"))
                self._dialog("История сообщения", "\n\n".join(parts))
                return
        if rows:
            parts = ["Оригинал · %s\n%s" % (
                _fmt_time(mo.messageOwner.date), rows[0]["old"] if rows[0]["old"] is not None else "(оригинал неизвестен)")]
            for i, r in enumerate(rows, 1):
                parts.append("Правка %d · %s\n%s" % (i, _fmt_time(r["ts"]), r["new"] if r["new"] else "(пусто)"))
            self._dialog("История сообщения", "\n\n".join(parts))
            return
        self._toast("Истории правок нет: сообщение не редактировалось", True)

    def _rekey(self, acc, chan, old, new):
        if old == new:
            return
        if len(self.rekeyed) > 3000:
            self.rekeyed.clear()
        self.rekeyed[(acc, chan, old)] = new
        with self.lock:
            self.db.execute(
                "UPDATE OR REPLACE msgs SET mid=? WHERE acc=? AND chan=? AND mid=?", (new, acc, chan, old))
            self.db.commit()

    def _hex(self, key, default):
        v = str(self.get_setting(key, default) or "").strip()
        if re.fullmatch(r"#[0-9a-fA-F]{6}", v):
            return v.upper()
        return default

    def _trash_hex(self):
        return self._hex("trash_color", "#B4B4B4")

    def _settings_items(self):
        """(подпись пункта, ключ настройки или None для цвета)."""
        on = lambda key, default: "ВКЛ" if bool(self.get_setting(key, default)) else "ВЫКЛ"
        return [
            ("Цвет мусорки: %s" % self._trash_hex(), None),
            ("Группы юзербота: %s" % on("relay_groups", False), "relay_groups"),
            ("Каналы юзербота: %s" % on("relay_channels", False), "relay_channels"),
            ("Боты юзербота: %s" % on("relay_bots", True), "relay_bots"),
        ]

    def _open_settings(self, act=None):
        """Окно настроек поверх текущего чата — команда .ds (без слов) вместо похода
        в Настройки → Плагины → Deleted Saver. Нажатие на пункт сразу меняет значение
        и переоткрывает то же окно, чтобы было видно новое состояние."""
        def _do():
            try:
                from ui.alert import AlertDialogBuilder
                a = act
                if a is None:
                    from client_utils import get_last_fragment
                    frag = get_last_fragment()
                    a = frag.getParentActivity() if frag is not None else None
                if a is None:
                    self._toast("Не удалось открыть настройки: нет открытого окна", error=True)
                    return

                rows = self._settings_items()
                labels = [r[0] for r in rows]

                def on_pick(bld, which):
                    try:
                        bld.dismiss()
                    except Exception:
                        pass
                    label, key = rows[which]
                    if key is None:
                        self._pick_color()
                        return
                    cur = bool(self.get_setting(key, key == "relay_bots"))
                    self.set_setting(key, not cur)
                    self._opts_changed()
                    self._open_settings(a)  # переоткрыть с новым состоянием

                b = AlertDialogBuilder(a, AlertDialogBuilder.ALERT_TYPE_MESSAGE)
                b.set_title("Настройки Deleted Saver")
                b.set_items(labels, on_pick)
                b.set_negative_button("Закрыть", lambda bl, w: bl.dismiss())
                b.create()
                b.set_cancelable(True)
                b.show()
            except Exception:
                _fail(traceback.format_exc())
                self._toast("Не удалось открыть настройки", error=True)
        try:
            run_on_ui_thread(_do)
        except Exception:
            self._toast("Не удалось открыть настройки", error=True)

    def _pick_color(self, key="trash_color", default="#B4B4B4", title="Цвет мусорки"):
        def _do():
            try:
                from client_utils import get_last_fragment
                act = get_last_fragment().getParentActivity()
                hx = self._hex(key, default)
                rgb = [int(hx[1:3], 16), int(hx[3:5], 16), int(hx[5:7], 16)]
                dens = float(act.getResources().getDisplayMetrics().density)
                dp = lambda x: int(x * dens)
                Color = jclass("android.graphics.Color")
                box = jclass("android.widget.LinearLayout")(act)
                box.setOrientation(1)
                box.setPadding(dp(22), dp(12), dp(22), dp(4))
                prev = jclass("android.widget.TextView")(act)
                prev.setGravity(17)
                prev.setTextSize(16.0)
                prev.setPadding(0, dp(14), 0, dp(14))
                lp = jclass("android.widget.LinearLayout$LayoutParams")(-1, -2)
                lp.bottomMargin = dp(8)
                box.addView(prev, lp)
                bars = []

                def refresh():
                    r, g, b = [int(x.getProgress()) for x in bars]
                    h = "#%02X%02X%02X" % (r, g, b)
                    prev.setBackgroundColor(Color.rgb(r, g, b))
                    prev.setText(h)
                    lum = 0.299 * r + 0.587 * g + 0.114 * b
                    prev.setTextColor(Color.BLACK if lum > 140 else Color.WHITE)
                listener = _SeekListener(refresh)
                for name, val in zip(("R", "G", "B"), rgb):
                    row = jclass("android.widget.LinearLayout")(act)
                    row.setOrientation(0)
                    row.setGravity(16)
                    lab = jclass("android.widget.TextView")(act)
                    lab.setText(name)
                    row.addView(lab)
                    sb = jclass("android.widget.SeekBar")(act)
                    sb.setMax(255)
                    sb.setProgress(val)
                    sb.setOnSeekBarChangeListener(listener)
                    bars.append(sb)
                    row.addView(sb, jclass("android.widget.LinearLayout$LayoutParams")(0, -2, 1.0))
                    box.addView(row)
                refresh()

                def save(*a):
                    r, g, b = [int(x.getProgress()) for x in bars]
                    self.set_setting(key, "#%02X%02X%02X" % (r, g, b))
                    self._trash_dr = None
                    self._toast("Цвет сохранён. У открытых сообщений обновится при перезаходе в чат")

                def reset(*a):
                    self.set_setting(key, default)
                    self._trash_dr = None
                    self._toast("Цвет сброшен")

                class _Click(dynamic_proxy(jclass("android.content.DialogInterface$OnClickListener"))):
                    def __init__(self, fn):
                        super().__init__()
                        self.fn = fn

                    def onClick(self, d, w):
                        try:
                            self.fn()
                        except Exception:
                            _fail(traceback.format_exc())

                b = jclass("android.app.AlertDialog$Builder")(act)
                b.setTitle(title)
                b.setView(box)
                b.setPositiveButton("Сохранить", _Click(save))
                b.setNeutralButton("Сбросить", _Click(reset))
                b.setNegativeButton("Отмена", None)
                b.show()
            except Exception:
                _fail(traceback.format_exc())
                self._toast("Не удалось открыть выбор цвета", error=True)
        run_on_ui_thread(_do)

    def _pick_pct(self):
        def _do():
            try:
                from client_utils import get_last_fragment
                act = get_last_fragment().getParentActivity()
                dens = float(act.getResources().getDisplayMetrics().density)
                box = jclass("android.widget.LinearLayout")(act)
                box.setOrientation(1)
                box.setPadding(int(22 * dens), int(14 * dens), int(22 * dens), int(4 * dens))
                lab = jclass("android.widget.TextView")(act)
                lab.setTextSize(16.0)
                box.addView(lab)
                sb = jclass("android.widget.SeekBar")(act)
                sb.setMax(100)
                sb.setProgress(int(self.get_setting("bubble_pct", 8)))
                box.addView(sb)

                def refresh():
                    lab.setText("Непрозрачность фона: %d%%  (0 = полностью прозрачный)" % int(sb.getProgress()))
                sb.setOnSeekBarChangeListener(_SeekListener(refresh))
                refresh()

                class _Click2(dynamic_proxy(jclass("android.content.DialogInterface$OnClickListener"))):
                    def __init__(self, fn):
                        super().__init__()
                        self.fn = fn

                    def onClick(self, d, w):
                        try:
                            self.fn()
                        except Exception:
                            _fail(traceback.format_exc())

                def save():
                    self.set_setting("bubble_pct", int(sb.getProgress()))
                    self._toast("Сохранено. Перезайди в чат")
                b = jclass("android.app.AlertDialog$Builder")(act)
                b.setTitle("Прозрачность пузыря")
                b.setView(box)
                b.setPositiveButton("Сохранить", _Click2(save))
                b.setNegativeButton("Отмена", None)
                b.show()
            except Exception:
                _fail(traceback.format_exc())
                self._toast("Не удалось открыть окно", error=True)
        run_on_ui_thread(_do)

    def _stroke_paint(self, dens):
        """(halo, line): тёмная подложка шире и цветная линия сверху — рамка видна на любом фоне."""
        P = jclass("android.graphics.Paint")
        st = jclass("android.graphics.Paint$Style").STROKE
        halo = getattr(self, "_halo", None)
        line = getattr(self, "_line", None)
        if halo is None:
            halo = P(1)
            halo.setStyle(st)
            line = P(1)
            line.setStyle(st)
            self._halo, self._line = halo, line
        halo.setStrokeWidth(4.0 * dens)
        halo.setColor(jint(0x59000000))  # старший бит не выставлен: значение и так помещается в знаковый int
        line.setStrokeWidth(2.0 * dens)
        line.setColor(jint(0x99FFFFFF - (1 << 32)))
        return halo, line

    def _pixel_trash(self, text_size):
        """Пиксельная мусорка 7x8 (без сглаживания), размер по высоте шрифта времени."""
        h = max(8, int(round(text_size * 0.95 / 8.0)) * 8)
        hx = self._trash_hex()
        d = getattr(self, "_trash_dr", None)
        if d is not None and getattr(self, "_trash_h", 0) == h and getattr(self, "_trash_hx", "") == hx:
            return d
        art = ["..###..", "#######", ".#####.", ".#.#.#.", ".#.#.#.", ".#.#.#.", ".#.#.#.", ".#####."]
        col = (0xFF000000 | int(hx[1:], 16)) - (1 << 32)
        px = []
        for row in art:
            for ch in row:
                px.append(col if ch == "#" else 0)
        bmp = jclass("android.graphics.Bitmap").createBitmap(
            jarray(jint)(px), 7, 8, jclass("android.graphics.Bitmap$Config").ARGB_8888)
        res = jclass("org.telegram.messenger.ApplicationLoader").applicationContext.getResources()
        d = jclass("android.graphics.drawable.BitmapDrawable")(res, bmp)
        d.setFilterBitmap(False)
        d.setAntiAlias(False)
        d.setBounds(0, 0, h * 7 // 8, h)
        self._trash_dr = d
        self._trash_h = h
        self._trash_hx = hx
        return d

    # ----- «как в AyuGram»: удалённые в личных чатах остаются в чате -----
    def _on_updates(self, param):
        if not self.get_setting("enabled", True) or not self.get_setting("keep_private", True):
            return
        acc = _get_field(param.thisObject, "currentAccount")
        if acc is None or int(acc) < 0:
            return
        acc = int(acc)
        bound = self._account()
        if bound is not None and acc != bound:
            return
        for u in _jlist(param.args[0]):
            if u is None or str(u.getClass().getSimpleName()) != "TL_updateDeleteMessages":
                continue
            ids = [int(x) for x in _jlist(u.messages)]
            keep = self._private_rows(acc, ids)
            self._mlog("upd: удалено %d, в кэше личных %d" % (len(ids), len(keep)))
            if not keep:
                continue
            lst = u.messages
            lst.clear()
            for m in ids:
                if m not in keep:
                    lst.add(jint(m))
            self._mark_kept(acc, keep)

    def _on_push_delete(self, param):
        if not self.get_setting("enabled", True) or not self.get_setting("keep_private", True):
            return
        acc = _get_field(param.thisObject, "currentAccount")
        if acc is None or int(acc) < 0:
            return
        acc = int(acc)
        bound = self._account()
        if bound is not None and acc != bound:
            return
        if int(param.args[2] or 0) != 0:
            return
        lst = param.args[1]
        ids = [int(x) for x in _jlist(lst)]
        keep = self._private_rows(acc, ids)
        self._mlog("push: удалено %d, в кэше личных %d" % (len(ids), len(keep)))
        if not keep:
            return
        lst.clear()
        for m in ids:
            if m not in keep:
                lst.add(jint(m))
        self._mark_kept(acc, keep)

    def is_kept(self, mo):
        """Сохранённое (удалённое) сообщение? Личные чаты — по id, группы и каналы — по паре чат+id."""
        acc, mid = int(mo.currentAccount), int(mo.getId())
        d = int(mo.getDialogId())
        if d > 0:
            return (acc, mid) in self.kept
        return (acc, d, mid) in self.kept_remote

    def _relay_info(self):
        try:
            cfg = _relay_cfg()
            with self.lock:
                c = self.db.execute("SELECT COUNT(*) c FROM remote").fetchone()["c"]
                r = self.db.execute("SELECT v FROM meta WHERE k='relay_since'").fetchone()
            return "%s, записей: %d, с %s" % (
                "настроен" if cfg else "НЕ настроен (нет DS-CONFIG)", c, r["v"] if r else "—")
        except Exception as e:
            return "ошибка: %s" % e

    OPTS_DEFAULT = {"groups": False, "channels": False, "bots": True}

    def _opts_now(self):
        return {"groups": bool(self.get_setting("relay_groups", False)),
                "channels": bool(self.get_setting("relay_channels", False)),
                "bots": bool(self.get_setting("relay_bots", True)),
                "skip": [self._target()] if self._target() else []}

    def _opts_changed(self):
        """Переключатель нажат: через пару секунд отправляем юзерботу итоговые настройки (одним сообщением)."""
        self._opts_ts = time.time()
        stamp = self._opts_ts

        def later():
            time.sleep(3)
            if getattr(self, "_opts_ts", 0) == stamp:
                self._push_opts()
        threading.Thread(target=later, daemon=True).start()

    def _push_opts(self, force=False):
        try:
            if not _relay_cfg():
                self._toast("Воркер ещё не настроен: настройки юзербота отправить некуда", True)
                return
            opts = self._opts_now()
            try:
                last = json.loads(str(self.get_setting("opts_sent", "") or "null"))
            except Exception:
                last = None
            if not force and (last or self.OPTS_DEFAULT) == opts:
                return
            acc = self._account()
            if acc is None:
                acc = int(jclass("org.telegram.messenger.UserConfig").selectedAccount)
            me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
            text = SETTINGS_PREFIX + base64.b64encode(json.dumps(opts).encode()).decode()
            SMP = jclass("org.telegram.messenger.SendMessagesHelper$SendMessageParams")
            SMH = jclass("org.telegram.messenger.SendMessagesHelper").getInstance(acc)
            run_on_ui_thread(lambda: SMH.sendMessage(SMP.of(text, me)))
            self.set_setting("opts_sent", json.dumps(opts))
            self._mlog("настройки юзербота отправлены: группы=%s каналы=%s боты=%s" % (
                opts["groups"], opts["channels"], opts["bots"]))
            self._toast("Настройки отправлены юзерботу")
        except Exception:
            _fail(traceback.format_exc())

    def _relay_start(self):
        if self._relay_started or not _relay_cfg():
            return
        self._relay_started = True
        threading.Thread(target=self._relay_loop, daemon=True).start()
        self._mlog("воркер подключён, слежу за удалёнными")

    def _relay_accept(self, acc, mid, text):
        """Сообщение «DS-CONFIG:<base64 json>» из «Избранного»: запоминаем настройки воркера."""
        body = text[len(CONFIG_PREFIX):].strip()
        dev = None
        if "|" in body:  # адресный конфиг: DS-CONFIG:<id устройства>|<base64>; чужой пропускаем
            dev, body = body.split("|", 1)
            if dev != self._dev_id():
                return False
        try:
            d = json.loads(base64.b64decode(body).decode("utf-8"))
            u, t, k = str(d["u"]).rstrip("/"), str(d["t"]), str(d["k"])
            if not u.startswith("https://") or len(t) < 16 or len(base64.b64decode(k)) != 32:
                raise ValueError("неверные значения")
        except Exception as e:
            self._mlog("DS-CONFIG: не разобрать (%s)" % str(e)[:60])
            return False
        self.set_setting("relay_cfg", json.dumps({"u": u, "t": t, "k": k}))
        _RELAY["cfg"] = (u, t, k)
        # сообщение не стираем: тот же аккаунт может быть открыт на другом телефоне, ему оно тоже нужно.
        # Когда все устройства настроены, юзербот убирает его командой --clear-config.
        self._mlog("DS-CONFIG принят: воркер %s" % u)
        if dev:
            self._saved_say(acc, ACK_PREFIX + dev)  # юзербот по подтверждению сотрёт конфиг, запрос и подтверждение
        self._relay_start()
        self._toast("Deleted Saver: воркер настроен")
        return True

    def _saved_say(self, acc, text):
        me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
        SMP = jclass("org.telegram.messenger.SendMessagesHelper$SendMessageParams")
        SMH = jclass("org.telegram.messenger.SendMessagesHelper").getInstance(acc)
        run_on_ui_thread(lambda: SMH.sendMessage(SMP.of(text, me)))

    def _hello_loop(self):
        """Нет настроек воркера: просим юзербота прислать их именно этому устройству (DS-HELLO:<id>)."""
        time.sleep(20)
        tries = 0
        while not _relay_cfg() and tries < 144:  # раз в 10 минут, сутки
            try:
                acc = self._account()
                if acc is None:
                    acc = int(jclass("org.telegram.messenger.UserConfig").selectedAccount)
                self._saved_say(acc, HELLO_PREFIX + self._dev_id())
                self._mlog("запрос настроек у юзербота отправлен (%s)" % self._dev_id())
            except Exception:
                _fail(traceback.format_exc())
            tries += 1
            time.sleep(600)

    def _relay_scan_saved(self):
        """При запуске ищем непринятый DS-CONFIG среди последних сообщений «Избранного»."""
        time.sleep(10)
        try:
            if _relay_cfg():
                return
            acc = self._account()
            if acc is None:
                acc = int(jclass("org.telegram.messenger.UserConfig").selectedAccount)
            me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
            for mid, text in self._tg_recent_texts(acc, me, 30):
                if text.startswith(CONFIG_PREFIX) and self._relay_accept(acc, mid, text):
                    break
        except Exception:
            _fail(traceback.format_exc())

    def _tg_recent_texts(self, acc, dialog, limit):
        out = []
        try:
            MS = jclass("org.telegram.messenger.MessagesStorage").getInstance(acc)
            Msg = jclass("org.telegram.tgnet.TLRPC$Message")
            ev = threading.Event()

            def work():
                try:
                    cur = MS.getDatabase().queryFinalized(
                        "SELECT mid, data FROM messages_v2 WHERE uid = %d ORDER BY mid DESC LIMIT %d" % (dialog, limit))
                    try:
                        while cur.next():
                            mid = int(cur.intValue(0))
                            data = cur.byteBufferValue(1)
                            if data is None:
                                continue
                            try:
                                tl = Msg.TLdeserialize(data, data.readInt32(False), False)
                                if tl is not None and tl.message:
                                    out.append((mid, str(tl.message)))
                            finally:
                                data.reuse()
                    finally:
                        cur.dispose()
                except Exception:
                    _fail(traceback.format_exc())
                finally:
                    ev.set()
            MS.getStorageQueue().postRunnable(_Run(work))
            ev.wait(3)
        except Exception:
            _fail(traceback.format_exc())
        return out

    def _dev_id(self):
        d = str(self.get_setting("dev_id", "") or "")
        if not d:
            d = "pl-" + "".join(random.choice("0123456789abcdef") for _ in range(6))
            self.set_setting("dev_id", d)
        return d

    def _relay_hb(self):
        """Сообщает воркеру «плагин запущен на этом устройстве» (раз в ~5 минут)."""
        cfg = _relay_cfg()
        if not cfg:
            return
        try:
            name = "%s %s" % (jclass("android.os.Build").MANUFACTURER, jclass("android.os.Build").MODEL)
        except Exception:
            name = "Android"
        _relay_post(cfg[0] + "/hb", cfg[1], {"id": self._dev_id(), "name": name, "kind": "plugin", "ver": __version__})

    def _devices_text(self):
        cfg = _relay_cfg()
        if not cfg:
            return "Воркер не настроен"
        d = json.loads(_relay_get(cfg[0] + "/devices", cfg[1]))
        now = int(d.get("now") or time.time())
        me = self._dev_id()
        lines = []
        for r in d.get("rows", []):
            age = max(0, now - int(r["seen"]))
            if age < 90:
                ago = "сейчас на связи"
            elif age < 3600:
                ago = "%d мин назад" % (age // 60)
            else:
                ago = "%d ч %d мин назад" % (age // 3600, age % 3600 // 60)
            who = "юзербот" if r["kind"] == "userbot" else "плагин"
            mark = " (это устройство)" if r["id"] == me else ""
            on = "🟢" if age < 600 else "🔴"
            lines.append("%s %s %s — %s, v%s, %s%s" % (on, who, r["id"], r["name"], r["ver"], ago, mark))
        return "\n".join(lines) or "Устройств пока нет"

    # ----- обновление по версии с воркера -----
    @staticmethod
    def _vtuple(s):
        try:
            return tuple(int(x) for x in str(s).strip().split("."))
        except Exception:
            return (0,)

    def _cached_core_version(self):
        """Версия ядра, лежащего в кэше загрузчика (то, что запустится после перезапуска Telegram)."""
        try:
            base = jclass("org.telegram.messenger.ApplicationLoader").applicationContext.getFilesDir().getAbsolutePath()
            with open(os.path.join(str(base), "deleted_saver_core.py"), "r", encoding="utf-8") as f:
                head = f.read(6000)
            m = re.search(r'^__version__\s*=\s*"([^"]+)"', head, re.M)
            return m.group(1) if m else None
        except Exception:
            return None

    def _check_update_pending(self):
        cv = self._cached_core_version()
        if cv and self._vtuple(cv) > self._vtuple(__version__):
            if self._update_pending != cv:
                self._update_pending = cv
                self._mlog("обновление %s скачано, нужен перезапуск Telegram" % cv)
            if not self._banner_started:
                self._banner_started = True
                threading.Thread(target=self._banner_loop, daemon=True).start()
            return True
        return False

    def _check_version(self):
        """Спрашиваем воркер, какая версия самая новая; если выше нашей — сразу скачиваем (через загрузчик)."""
        if self._check_update_pending():
            return
        cfg = _relay_cfg()
        if not cfg:
            return
        latest = json.loads(_relay_get(cfg[0] + "/version", cfg[1])).get("latest")
        if not latest or self._vtuple(latest) <= self._vtuple(__version__):
            return
        fn = globals().get("_ds_update_now")
        if fn is None:
            return
        self._mlog("на воркере версия %s, у нас %s — скачиваю" % (latest, __version__))
        res = fn()
        self._mlog("загрузчик: %s" % res)
        self._check_update_pending()

    def _banner_loop(self):
        """Плашка под папками (список чатов) не уходит, пока плагин не перезапущен. Если её нельзя нарисовать
        в этой версии Telegram, показываем обычное сообщение снизу раз в минуту."""
        self._toast("Deleted Saver: доступна версия %s. Перезапусти Telegram" % self._update_pending)
        self._refresh_hint()
        while self._update_pending:
            time.sleep(60)
            if not STATE.get("hooks_hint"):
                self._toast("Deleted Saver: доступна версия %s. Перезапусти Telegram" % self._update_pending)
            else:
                self._refresh_hint()

    def _on_dialogs_hint(self, param):
        if not getattr(self, "_update_pending", None):
            return
        self._apply_hint(param.thisObject)

    def _apply_hint(self, act):
        """Рисует плашку «доступно обновление» в верхней панели конкретного экрана DialogsActivity.
        Вызывается и из хука updateDialogsHint(), и проактивно из _refresh_hint(), когда Telegram
        сам этот метод не вызвал (из-за этого плашка раньше появлялась не всегда)."""
        if act is None or not getattr(self, "_update_pending", None):
            return
        try:
            cell = _get_field(act, "dialogsHintCell")
            panel = _get_field(act, "topPanelLayout")
            if cell is None or panel is None:
                return
            if _get_field(act, "folderId") or _get_field(act, "initialDialogsType"):
                return  # только главный список чатов
            WR = jclass("java.lang.ref.WeakReference")
            acts = self._hint_acts
            for r in list(acts):
                k = r.get()
                if k is None:
                    acts.remove(r)
                elif k.equals(act):
                    break
            else:
                acts.append(WR(act))
                del acts[:-4]
            cell.clear()
            cell.setText("Deleted Saver: версия %s" % self._update_pending,
                         "Обновление скачано. Нажми, чтобы перезапустить Telegram")
            cell.setOnClickListener(_HintClick(lambda a=act: self._confirm_restart(a)))
            panel.setViewVisible(cell, True)
        except Exception:
            _fail(traceback.format_exc())

    def _confirm_restart(self, frag, ver=None):
        """Клик по плашке: предупреждаем, что сейчас будет перезапуск, и по подтверждению — жёстко рестартуем Telegram.
        frag — любой текущий фрагмент (BaseFragment), не обязательно DialogsActivity: настоящий Activity
        для диалога берём через getParentActivity(). Диалог — через родной ui.alert.AlertDialogBuilder
        (тема/цвета как у самого Telegram), а не голый android.app.AlertDialog — раньше окно выглядело
        чужеродным системным попапом. ver задаётся явно командой .ds test-dialog для проверки вида окна
        без ожидания реального обновления; без неё берётся self._update_pending.
        Клик по плашке и так идёт в UI-потоке, но .ds test-dialog зовёт эту функцию из обработчика
        отправки сообщения (не гарантированно UI-поток) — поэтому всё здесь на run_on_ui_thread."""
        def _do():
            try:
                act = None
                try:
                    act = frag.getParentActivity() if frag is not None else None
                except Exception:
                    _fail(traceback.format_exc())
                if act is None or act.isFinishing():
                    self._restart_app()
                    return

                from ui.alert import AlertDialogBuilder

                def _on_restart(bld, which):
                    try:
                        bld.dismiss()
                    except Exception:
                        pass
                    self._restart_app()

                def _on_cancel(bld, which):
                    try:
                        bld.dismiss()
                    except Exception:
                        pass

                v = ver if ver is not None else self._update_pending
                b = AlertDialogBuilder(act, AlertDialogBuilder.ALERT_TYPE_MESSAGE)
                b.set_title("Обновление Deleted Saver")
                b.set_message("Доступна версия %s. Telegram сейчас закроется и перезапустится, чтобы применить обновление." % v)
                b.set_positive_button("Перезапустить", _on_restart)
                b.set_negative_button("Отмена", _on_cancel)
                b.create()
                b.set_cancelable(True)
                b.show()
            except Exception:
                _fail(traceback.format_exc())
                self._toast("Не удалось открыть диалог подтверждения", error=True)
        try:
            run_on_ui_thread(_do)
        except Exception:
            _fail(traceback.format_exc())
            self._toast("Не удалось открыть диалог подтверждения", error=True)

    def _restart_app(self):
        """Жёсткий перезапуск процесса Telegram: ставим intent на релонч и убиваем процесс."""
        try:
            ctx = jclass("org.telegram.messenger.ApplicationLoader").applicationContext
            pkg = ctx.getPackageName()
            intent = ctx.getPackageManager().getLaunchIntentForPackage(pkg)
            if intent is None:
                self._toast("Не удалось перезапустить автоматически. Закрой Telegram полностью и открой снова", error=True)
                return
            Intent = jclass("android.content.Intent")
            intent.setFlags(int(Intent.FLAG_ACTIVITY_NEW_TASK) | int(Intent.FLAG_ACTIVITY_CLEAR_TASK))
            ctx.startActivity(intent)
            Process = jclass("android.os.Process")
            Process.killProcess(Process.myPid())
            jclass("java.lang.System").exit(0)
        except Exception:
            _fail(traceback.format_exc())
            self._toast("Не удалось перезапустить автоматически. Закрой Telegram полностью и открой снова", error=True)

    def _refresh_hint(self):
        m = self._hint_method

        def _do():
            for r in list(self._hint_acts):
                a = r.get()
                if a is None or a.getFragmentView() is None:
                    self._hint_acts.remove(r)
                    continue
                if m is not None:
                    try:
                        m.invoke(a)
                        continue
                    except Exception:
                        _fail(traceback.format_exc())
                self._apply_hint(a)
            # Telegram вызывает updateDialogsHint() не всегда (только по своим внутренним поводам —
            # смена статуса сети, прокси и т.п.), поэтому список выше может быть пуст даже когда
            # список чатов открыт. Раньше из-за этого плашка появлялась не всегда. Подстраховка:
            # находим текущий видимый экран напрямую и, если это главный список чатов, рисуем
            # плашку на нём, не дожидаясь естественного вызова.
            try:
                from client_utils import get_last_fragment
                cur = get_last_fragment()
                if cur is not None and str(cur.getClass().getSimpleName()) == "DialogsActivity":
                    known = any(r.get() is not None and r.get().equals(cur) for r in self._hint_acts)
                    if not known:
                        # важно звать настоящий updateDialogsHint() через рефлексию, а не _apply_hint
                        # напрямую: поля dialogsHintCell/topPanelLayout, похоже, лениво создаются
                        # только внутри самого метода. Вызов добавит фрагмент в _hint_acts через хук.
                        if m is not None:
                            try:
                                m.invoke(cur)
                            except Exception:
                                _fail(traceback.format_exc())
                        else:
                            self._apply_hint(cur)
            except Exception:
                _fail(traceback.format_exc())
        try:
            run_on_ui_thread(_do)
        except Exception:
            pass

    def _relay_loop(self):
        time.sleep(6)
        fails = 0
        tick = 0
        while True:
            try:
                if tick % 5 == 0:
                    try:
                        self._relay_hb()
                    except Exception as e:
                        self._mlog("пульс: %s" % str(e)[:80])
                    try:
                        self._check_version()
                    except Exception as e:
                        self._mlog("версия: %s" % str(e)[:80])
                tick += 1
                self._relay_pull()
                fails = 0
            except Exception as e:
                fails += 1
                if fails in (1, 10, 60):
                    self._mlog("воркер: ошибка (%s)" % str(e)[:80])
            time.sleep(60)

    def _relay_pull(self, force_all=False):
        """Забирает с воркера записи, удалённые после последней проверки; возвращает сколько новых."""
        cfg = _relay_cfg()
        if not cfg:
            return 0
        url, token, key = cfg
        with self.lock:
            r = self.db.execute("SELECT v FROM meta WHERE k='relay_since'").fetchone()
        since = 0 if force_all or r is None else int(r["v"])
        total, last = 0, since
        tgt = self._target()
        with self.lock:
            if tgt:
                self.db.execute("DELETE FROM remote WHERE chat=?", (tgt,))
                self.db.commit()
            known = {(int(x["chat"]), int(x["mid"])): int(x["del_ts"])
                     for x in self.db.execute("SELECT chat, mid, del_ts FROM remote").fetchall()}
        while True:
            body = json.loads(_relay_get("%s/deleted?since=%d&limit=500" % (url, since), token))
            rows = body.get("rows") or []
            batch = []
            for row in rows:
                last = max(last, int(row["del_ts"]))
                if tgt and int(row["chat"]) == tgt:
                    continue
                if known.get((int(row["chat"]), int(row["mid"]))) == int(row["del_ts"]):
                    continue  # уже есть: не расшифровываем и не трогаем (иначе слетают скачанные файлы)
                try:
                    d = _relay_decrypt(key, row["data"])
                except Exception:
                    self._mlog("воркер: не расшифровать #%s (другой ключ?)" % row.get("mid"))
                    continue
                batch.append((int(row["chat"]), int(row["mid"]), int(row["ts"]), int(row["del_ts"]),
                              json.dumps(d, ensure_ascii=False)))
            if batch:  # одна запись в базу на страницу, а не по одной (блокировка базы тормозила интерфейс)
                with self.lock:
                    self.db.executemany(
                        "INSERT OR REPLACE INTO remote(chat, mid, ts, del_ts, js) VALUES(?,?,?,?,?)", batch)
                    self.db.commit()
                total += len(batch)
            if len(rows) < 500:
                break
            since = last
        try:
            self._relay_media_retry(url, token, key)
        except Exception:
            _fail(traceback.format_exc())
        # на секунду раньше: повторная запись идемпотентна, зато ничего не теряется на границе
        with self.lock:
            self.db.execute("INSERT OR REPLACE INTO meta(k, v) VALUES('relay_since', ?)", (str(max(0, last - 1)),))
            self.db.commit()
        if total:
            self._mlog("воркер: получено удалённых: %d" % total)
        return total

    def _relay_media_retry(self, url, token, key, limit=3):
        """Докачивает файлы (фото/голосовые/кружки) удалённых сообщений с воркера и кладёт рядом с записью."""
        with self.lock:
            rows = self.db.execute(
                "SELECT chat, mid, js FROM remote WHERE js LIKE '%\"file\": {%' AND js NOT LIKE '%\"local\"%' "
                "AND js NOT LIKE '%\"nofile\"%' ORDER BY del_ts DESC LIMIT ?", (limit,)).fetchall()
        if not rows:
            return
        base = os.path.join(self.media_dir, "relay")
        os.makedirs(base, exist_ok=True)
        for r in rows:
            d = json.loads(r["js"])
            meta = d.get("file") or {}
            if not int(meta.get("n") or 0):
                d["nofile"] = True  # файла у записи нет (например, обычный документ): остаётся подпись
                with self.lock:
                    self.db.execute("UPDATE remote SET js=? WHERE chat=? AND mid=?",
                                    (json.dumps(d, ensure_ascii=False), r["chat"], r["mid"]))
                    self.db.commit()
                continue
            try:
                parts = []
                n = int(meta.get("n") or 0)
                for i in range(n):
                    body = json.loads(_relay_get("%s/blob?chat=%d&mid=%d&idx=%d" % (url, r["chat"], r["mid"], i), token, 30))
                    if not body.get("data"):
                        raise RuntimeError("нет куска %d из %d" % (i, n))
                    parts.append(body["data"])
                data = _relay_decrypt_bytes(key, "".join(parts))
                ext = (meta.get("ext") or "").lstrip(".") or {"photo": "jpg", "voice": "ogg"}.get(meta.get("kind"), "mp4")
                path = os.path.join(base, "%d_%d.%s" % (r["chat"], r["mid"], ext))
                with open(path, "wb") as f:
                    f.write(data)
                d["local"] = path
                self._mlog("воркер: файл #%d получен (%s, %d КБ)" % (r["mid"], meta.get("kind"), len(data) // 1024))
            except Exception as e:
                # куска нет (юзербот не успел скачать) — больше не пробуем, останется подпись
                msg = str(e)
                if "нет куска" in msg:
                    d["nofile"] = True
                self._mlog("воркер: файл #%d: %s" % (r["mid"], msg[:70]))
                if "nofile" not in d:
                    continue
            with self.lock:
                self.db.execute("UPDATE remote SET js=? WHERE chat=? AND mid=?",
                                (json.dumps(d, ensure_ascii=False), r["chat"], r["mid"]))
                self.db.commit()

    def _remote_media(self, acc, d, m):
        """Подставляет в TL-сообщение настоящее медиа из скачанного файла; False — осталась подпись."""
        path = d.get("local")
        meta = d.get("file") or {}
        if not path or not os.path.exists(path):
            return False
        T = lambda n: jclass("org.telegram.tgnet.TLRPC$" + n)
        kind = meta.get("kind")
        uid = (int(d["chat"]) << 20) ^ int(d["mid"])  # стабильный «id» файла
        fake = -abs(uid) - 1000
        size = os.path.getsize(path)
        if kind == "photo":
            ps = T("TL_photoSize")()
            ps.type = "x"
            ps.w = int(meta.get("w") or 800)
            ps.h = int(meta.get("h") or 600)
            ps.size = int(size)
            loc = T("TL_fileLocationToBeDeprecated")()
            loc.volume_id = int(fake)
            loc.local_id = 7
            ps.location = loc
            photo = T("TL_photo")()
            photo.id = int(fake)
            photo.date = int(d["date"])
            photo.dc_id = 2
            photo.sizes.add(ps)
            dest = jclass("org.telegram.messenger.FileLoader").getInstance(acc).getPathToAttach(ps)
            dest = str(dest.getAbsolutePath())
            if not os.path.exists(dest):
                os.makedirs(os.path.dirname(dest), exist_ok=True)
                shutil.copyfile(path, dest)
            media = T("TL_messageMediaPhoto")()
            media.photo = photo
            media.flags = 1
        elif kind in ("voice", "round", "video"):
            doc = T("TL_document")()
            doc.id = int(fake)
            doc.access_hash = 0
            doc.date = int(d["date"])
            doc.dc_id = 2
            doc.size = int(size)
            doc.mime_type = str(meta.get("mime") or ("audio/ogg" if kind == "voice" else "video/mp4"))
            doc.localPath = path
            dur = int(meta.get("dur") or 0)
            if kind == "voice":
                a = T("TL_documentAttributeAudio")()
                a.voice = True
                a.duration = dur
                wave = meta.get("wave")
                if wave:
                    a.waveform = _jbytes(base64.b64decode(wave))
                    a.flags = 1024 | 4
                else:
                    a.flags = 1024
            else:
                a = T("TL_documentAttributeVideo")()
                a.round_message = (kind == "round")
                a.duration = dur
                a.w = int(meta.get("w") or 384)
                a.h = int(meta.get("h") or 384)
                a.flags = 1 if kind == "round" else 0
            doc.attributes.add(a)
            media = T("TL_messageMediaDocument")()
            media.document = doc
            media.flags = 1
        else:
            return False
        m.media = media
        m.flags = int(m.flags) | 512
        m.attachPath = path
        m.media_unread = False
        return True

    def _remote_ids(self, dialog):
        if dialog and dialog == self._target():
            return {}  # группа «Удалёнки» сама не восстанавливается: иначе удалённое там возвращалось бы обратно
        with self.lock:
            rows = self.db.execute("SELECT mid, js FROM remote WHERE chat=?", (int(dialog),)).fetchall()
        # служебные сообщения DS-CONFIG в чат не возвращаем
        return {int(r["mid"]): r["js"] for r in rows if CONFIG_PREFIX not in r["js"][:200]}

    def _remote_tl(self, acc, dialog, js):
        """TLRPC.Message из записи юзербота (текст; медиа — подпись-заглушка)."""
        d = json.loads(js)
        T = lambda n: jclass("org.telegram.tgnet.TLRPC$" + n)
        m = T("TL_message")()
        m.id = int(d["mid"])
        m.date = int(d["date"])
        text = d.get("text") or ""
        lab = _KIND_LABEL.get(d.get("kind") or "", "📎 Вложение" if d.get("kind") else "")
        m.message = (lab + ("\n" + text if text else "")) if lab else text
        out = bool(d.get("out"))
        me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
        flags = 2 if out else 0
        if dialog > 0:
            pe = T("TL_peerUser")()
            pe.user_id = int(dialog)
            fr = T("TL_peerUser")()
            fr.user_id = int(d.get("from") or (me if out else dialog))
            m.from_id = fr
            flags |= 256
        else:
            chat = jclass("org.telegram.messenger.MessagesController").getInstance(acc).getChat(-dialog)
            is_ch = chat is not None and bool(jclass("org.telegram.messenger.ChatObject").isChannel(chat))
            broadcast = is_ch and not bool(getattr(chat, "megagroup", False))
            if is_ch:
                pe = T("TL_peerChannel")()
                pe.channel_id = int(-dialog)
            else:
                pe = T("TL_peerChat")()
                pe.chat_id = int(-dialog)
            if broadcast:
                m.post = True
                flags |= 16384
            elif int(d.get("from") or 0) > 0:
                fr = T("TL_peerUser")()
                fr.user_id = int(d["from"])
                m.from_id = fr
                flags |= 256
        m.peer_id = pe
        m.out = out
        m.unread = False
        m.dialog_id = int(dialog)
        m.flags = flags
        m.media = T("TL_messageMediaEmpty")()
        if RELAY_MEDIA and d.get("file"):
            try:
                if self._remote_media(acc, d, m):
                    m.message = text  # подпись, если была; метка «📷 Фото» уже не нужна
                    return m
            except Exception:
                _fail(traceback.format_exc())
                m.media = T("TL_messageMediaEmpty")()
                m.flags = flags
        return m

    def _history_merge(self, acc, args):
        """args — Object[] уведомления messagesDidLoad: [0]=dialog, [2]=ArrayList<MessageObject> (новые первыми)."""
        dialog = int(args[0])
        with self.lock:
            kids = [int(r["mid"]) for r in self.db.execute(
                "SELECT mid FROM kept WHERE acc=? AND dialog=?", (acc, dialog)).fetchall()]
        bound = self._account()
        remote = {}
        try:
            me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
            if (bound is None or bound == acc) and dialog not in self._ignored():
                remote = self._remote_ids(dialog)
        except Exception:
            _fail(traceback.format_exc())
        kids = sorted(set(kids) | set(remote))
        if not kids:
            return
        arr = args[2]
        n = int(arr.size())
        if n == 0:
            return
        have = set()
        for i in range(n):
            have.add(int(arr.get(i).getId()))
        mn = min(have)
        miss = [m for m in kids if m not in have and m >= mn]
        if not miss:
            return
        msgs = self._tg_load_messages(acc, dialog, miss)
        got = set(mid for mid, _ in msgs)
        for mid in miss:
            if mid not in got and mid in remote:
                try:
                    msgs.append((mid, self._remote_tl(acc, dialog, remote[mid])))
                    if dialog > 0:
                        self.kept.add((acc, mid))
                    else:
                        self.kept_remote.add((acc, dialog, mid))
                except Exception:
                    _fail(traceback.format_exc())
        if not msgs:
            self._mlog("история: не удалось достать %d сохранённых" % len(miss))
            return
        MO = jclass("org.telegram.messenger.MessageObject")
        add = []
        for mid, tl in msgs:
            try:
                if dialog < 0 and mid in remote:
                    self.kept_remote.add((acc, dialog, mid))
                add.append((mid, MO(acc, tl, True, True)))
            except Exception:
                _fail(traceback.format_exc())
        if not add:
            return
        items = [(int(arr.get(i).getId()), arr.get(i)) for i in range(n)] + add
        items.sort(key=lambda t: -t[0])
        arr.clear()
        for _, o in items:
            arr.add(o)
        self._mlog("история: возвращено удалённых в чат: %d" % len(add))

    def _tg_load_messages(self, acc, dialog, ids):
        """TLRPC.Message из базы Telegram: [(mid, message)]."""
        out = []
        try:
            MS = jclass("org.telegram.messenger.MessagesStorage").getInstance(acc)
            Msg = jclass("org.telegram.tgnet.TLRPC$Message")
            ev = threading.Event()

            def work():
                try:
                    cur = MS.getDatabase().queryFinalized(
                        "SELECT mid, data FROM messages_v2 WHERE uid = %d AND mid IN(%s)"
                        % (dialog, ",".join(str(int(x)) for x in ids)))
                    try:
                        while cur.next():
                            mid = int(cur.intValue(0))
                            data = cur.byteBufferValue(1)
                            if data is None:
                                continue
                            try:
                                tl = Msg.TLdeserialize(data, data.readInt32(False), False)
                                if tl is not None:
                                    try:
                                        tl.readAttachPath(data, int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId()))
                                    except Exception:
                                        pass
                                    tl.id = mid
                                    out.append((mid, tl))
                            finally:
                                data.reuse()
                    finally:
                        cur.dispose()
                except Exception:
                    _fail(traceback.format_exc())
                finally:
                    ev.set()
            MS.getStorageQueue().postRunnable(_Run(work))
            ev.wait(2)
        except Exception:
            _fail(traceback.format_exc())
        return out

    def _tg_private(self, acc, ids):
        """Какие из id лежат в собственной базе Telegram как сообщения личных чатов: {mid: dialog}.
        Нужно для сообщений, которые плагин не успел закэшировать (пришли, пока чат/приложение не были открыты)."""
        out = {}
        if not ids:
            return out
        try:
            MS = jclass("org.telegram.messenger.MessagesStorage").getInstance(acc)
            ev = threading.Event()

            def work():
                try:
                    for i in range(0, len(ids), 300):
                        chunk = ids[i:i + 300]
                        cur = MS.getDatabase().queryFinalized(
                            "SELECT mid, uid FROM messages_v2 WHERE mid IN(%s) AND is_channel = 0 AND uid > 0"
                            % ",".join(str(int(x)) for x in chunk))
                        try:
                            while cur.next():
                                out[int(cur.intValue(0))] = int(cur.longValue(1))
                        finally:
                            cur.dispose()
                finally:
                    ev.set()
            MS.getStorageQueue().postRunnable(_Run(work))
            ev.wait(3)
        except Exception:
            _fail(traceback.format_exc())
        return out

    def _private_rows(self, acc, ids):
        """Какие из удалённых id — сообщения личных чатов, которые мы видели (есть в кэше)."""
        if not ids:
            return set()
        me = 0
        try:
            me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
        except Exception:
            pass
        ignored = self._ignored()
        out = set()
        with self.lock:
            for i in range(0, len(ids), 400):
                chunk = ids[i:i + 400]
                rows = self.db.execute(
                    "SELECT mid, dialog FROM msgs WHERE acc=? AND chan=0 AND dialog>0 AND mid IN (%s)"
                    % ",".join("?" * len(chunk)), [acc] + chunk).fetchall()
                for r in rows:
                    if r["dialog"] == me or r["dialog"] in ignored:
                        continue  # «Избранное» и игнорируемые чаты удаляются как обычно
                    if (acc, r["mid"]) in self.self_deleted:
                        continue
                    out.add(int(r["mid"]))
        # то, чего нет в кэше плагина, ищем в базе самого Telegram
        known = set(out)
        rest = [m for m in ids if m not in known and (acc, m) not in self.self_deleted]
        extra = 0
        if rest:
            for m, d in self._tg_private(acc, rest).items():
                if d == me or d in ignored:
                    continue
                self._extra[(acc, m)] = d
                out.add(m)
                extra += 1
        if extra:
            self._mlog("из базы Telegram (нет в кэше плагина): %d" % extra)
        return out

    def _mark_kept(self, acc, mids):
        now = int(time.time())
        with self.lock:
            for m in mids:
                self.kept.add((acc, m))
                self.db.execute(
                    "INSERT OR IGNORE INTO kept(acc, mid, dialog, ts) "
                    "SELECT acc, mid, dialog, ? FROM msgs WHERE acc=? AND chan=0 AND mid=?", (now, acc, m))
                if (acc, m) in self._extra:
                    self.db.execute("INSERT OR IGNORE INTO kept(acc, mid, dialog, ts) VALUES(?,?,?,?)",
                                    (acc, m, self._extra.pop((acc, m)), now))
            self.db.commit()
        if self.get_setting("keep_forward", False):
            self.q.put(("del", acc, 0, sorted(mids)))
        else:
            bm = [m for m in mids if self._buf_has(acc, 0, m)]
            if bm:
                self.q.put(("del", acc, 0, sorted(bm)))

    def _get(self, acc, chan, mid):
        with self.lock:
            return self.db.execute(
                "SELECT * FROM msgs WHERE acc=? AND chan=? AND mid=?", (acc, chan, mid)).fetchone()

    def _drop(self, acc, chan, mid):
        with self.lock:
            self.db.execute("DELETE FROM msgs WHERE acc=? AND chan=? AND mid=?", (acc, chan, mid))
            self.db.commit()

    # ----- filters -----
    def _kind(self, acc, dialog):
        if dialog > 0:
            return "private"
        mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
        chat = mc.getChat(-dialog)
        if chat is not None and getattr(chat, "broadcast", False) and not getattr(chat, "megagroup", False):
            return "channel"
        return "group"

    def _passes(self, acc, dialog, out):
        if not self.get_setting("enabled", True):
            return False
        target = self._target()
        if not target or dialog == target:
            return False
        if dialog in self._ignored():
            return False
        if out and not self.get_setting("save_own", False):
            return False
        return bool(self.get_setting("kind_" + self._kind(acc, dialog), self._kind(acc, dialog) != "channel"))

    # ----- events -----
    def _on_edit(self, rec):
        row = self._get(rec["acc"], rec["chan"], rec["mid"])
        self._store(rec, True)
        if row is None:
            # сообщения нет в кэше: отличить правку от реакции/другого обновления нельзя, оригинала всё равно нет
            if rec["edit_date"] >= time.time() - 120:
                self._mlog("обновление #%s без оригинала в кэше — правку не записываю (реакция?)" % rec["mid"])
            return
        old = row["text"]
        if old == rec["text"]:
            return
        # история правок пишется всегда (кроме игнорируемых чатов) — её показывает пункт «История» в меню
        if rec["dialog"] not in self._ignored() and rec["dialog"] != self._target():
            self._record_edit(rec, old)
            self._mlog("правка #%s записана (%d → %d симв.)" % (rec["mid"], len(old), len(rec["text"])))
        if not self.get_setting("save_edited", True):
            return
        if rec["dialog"] > 0 and self.get_setting("keep_private", True):
            return  # в личных чатах правки не шлём отдельно: они войдут в сообщение об удалении, остальное — в «Истории»
        if not self._passes(rec["acc"], rec["dialog"], rec["out"]):
            return
        who = rec["sender"] or "?"
        block = "✏️ Изменено · %s\n👤 %s · %s\n" % (_fmt_time(rec["edit_date"] or time.time()), who, _fmt_time(rec["date"]))
        if rec["media"]:
            block += rec["media"] + "\n"
        block += "\nБыло:\n%s\n\nСтало:\n%s" % (old if old is not None else "(оригинал неизвестен)", rec["text"])
        self._forward(rec["acc"], rec["dialog"], block,
                      claim="e:%d:%d:%d" % (rec["dialog"], rec["mid"], int(rec["edit_date"] or 0)))

    def _buf_copies_gone(self, acc, ids):
        """Копию в General стёрли руками — забываем её, при удалении оригинала сработает обычный путь (из файла)."""
        with self.lock:
            rows = self.db.execute(
                "SELECT chan, mid FROM buf WHERE acc=? AND copy_id IN (%s)" % ",".join("?" * len(ids)),
                [acc] + list(ids)).fetchall()
            if rows:
                self.db.execute("DELETE FROM buf WHERE acc=? AND copy_id IN (%s)" % ",".join("?" * len(ids)),
                                [acc] + list(ids))
                self.db.commit()
        for r in rows:
            self.buf_mo.pop((acc, r["chan"], r["mid"]), None)
        if rows:
            self._mlog("буфер: копию в General стёрли (%d) — перенос будет из файла" % len(rows))

    def _on_delete(self, acc, chan, ids):
        tgt = self._target()
        if tgt and chan and int(chan) == -int(tgt):
            self._buf_copies_gone(acc, ids)
            return
        if not self.get_setting("save_deleted", True):
            return
        now = time.time()
        STATE["dels"] += len(ids)
        sent = extra = 0
        for mid in ids:
            ts = self.self_deleted.pop((acc, mid), None)
            row = self._get(acc, chan, mid)
            if row is None:
                self._mlog("удаление #%d: нет в кэше" % mid)
                continue
            try:
                has = bool(row["media_path"]) and os.path.exists(row["media_path"])
                self._mlog("удаление #%d: тип=%s файл=%s" % (mid, row["kind"] or "-", "есть" if has else "нет"))
            except Exception:
                pass
            self._drop(acc, chan, mid)
            buf = self._buf_pop(acc, chan, mid)
            # то, что я сам удалил, пропускаем — кроме моих сообщений при включённом «Мои сообщения»
            if ts is not None and now - ts < 120 and not (row["out"] and (buf or self.get_setting("save_own", False))):
                if buf:
                    self._buf_delete_copy(acc, buf["copy_id"])
                continue
            if not (self._passes(acc, row["dialog"], row["out"])
                    or (buf and self._passes(acc, row["dialog"], 0))):
                if buf:
                    self._buf_delete_copy(acc, buf["copy_id"])
                continue
            if sent >= MAX_DELETE_BATCH:
                extra += 1
                continue
            block = "🗑 Удалено\n👤 %s · %s\n" % (row["sender"] or "?", _fmt_time(row["date"]))
            if row["media"]:
                block += row["media"] + "\n"
            if row["text"]:
                block += "\n" + row["text"]
            try:
                with self.lock:
                    eds = self.db.execute(
                        "SELECT ts, old, new FROM edits WHERE acc=? AND chan=? AND mid=? ORDER BY ts, rowid",
                        (acc, chan, mid)).fetchall()
                if eds:
                    block += "\n\n✏️ Сообщение редактировали (%d):\nОригинал:\n%s" % (
                        len(eds), eds[0]["old"] if eds[0]["old"] is not None else "(неизвестен)")
                    for i, e in enumerate(eds, 1):
                        block += "\n\nПравка %d · %s:\n%s" % (i, _fmt_time(e["ts"]), e["new"] or "(пусто)")
                    if len(block) > 3800:
                        block = block[:3800] + "…"
            except Exception:
                _fail(traceback.format_exc())
            if buf and self._buf_move(acc, row, buf, block):
                sent += 1
                continue
            self._forward(acc, row["dialog"], block, row, claim="d:%d:%d" % (row["dialog"], mid), claim_delay=0 if buf else 6)
            sent += 1
        if extra:
            last = None
            self._toast("Удалено ещё %d сообщений (пропущено, лимит пачки)" % extra)
        # чистим протухшие записи «я удалил сам»
        for k in [k for k, v in self.self_deleted.items() if now - v > 300]:
            self.self_deleted.pop(k, None)

    # ----- titles / topics -----
    def _title(self, acc, dialog, strict=False):
        """Название чата. strict=True: если чат ещё не загружен — None (а не id), чтобы не переименовывать темы в id."""
        miss = None if strict else str(dialog)
        try:
            mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
            MS = jclass("org.telegram.messenger.MessagesStorage").getInstance(acc)
            if dialog > 0:
                me = int(jclass("org.telegram.messenger.UserConfig").getInstance(acc).getClientUserId())
                if dialog == me:
                    return "Избранное"
                u = mc.getUser(dialog)
                if u is None:
                    try:
                        u = MS.getUserSync(int(dialog))
                        if u is not None:
                            mc.putUser(u, True)
                    except Exception:
                        u = None
                if u is None:
                    return miss
                UO = jclass("org.telegram.messenger.UserObject")
                name = str(UO.getUserName(u)).strip()
                un = None
                try:
                    un = UO.getPublicUsername(u)
                except Exception:
                    un = getattr(u, "username", None)
                if un:
                    name += " (@%s)" % un
                return name or miss
            ch = mc.getChat(-dialog)
            if ch is None:
                try:
                    ch = MS.getChatSync(int(-dialog))
                    if ch is not None:
                        mc.putChat(ch, True)
                except Exception:
                    ch = None
            return (str(ch.title) if ch is not None else "").strip() or miss
        except Exception:
            return miss

    def _call(self, acc, req, timeout=25):
        ev = threading.Event()
        box = {}

        def cb(resp, err):
            box["r"], box["e"] = resp, err
            ev.set()

        jclass("org.telegram.tgnet.ConnectionsManager").getInstance(acc).sendRequest(req, _Delegate(cb))
        ev.wait(timeout)
        return box.get("r"), box.get("e")

    def _err_text(self, err):
        try:
            return str(err.text) if err is not None else None
        except Exception:
            return "ERROR"

    def _process(self, acc, resp):
        try:
            jclass("org.telegram.messenger.MessagesController").getInstance(acc).processUpdates(resp, False)
        except Exception:
            pass

    def _with_flood(self, acc, make_req):
        resp, err = self._call(acc, make_req())
        t = self._err_text(err)
        if t and t.startswith("FLOOD_WAIT_"):
            try:
                time.sleep(min(int(t.split("_")[-1]), 60) + 1)
            except Exception:
                time.sleep(5)
            resp, err = self._call(acc, make_req())
            t = self._err_text(err)
        return resp, t

    @staticmethod
    def _topic_id_from(resp):
        ups = getattr(resp, "updates", None)
        if ups is None:
            return 0
        ids = []
        for u in _jlist(ups):
            m = getattr(u, "message", None)
            if m is None:
                continue
            act = getattr(m, "action", None)
            if act is not None and "TopicCreate" in str(act.getClass().getSimpleName()):
                return int(m.id)
            ids.append(int(m.id))
        return min(ids) if ids else 0

    def _ensure_chat(self, acc, target):
        """Группа назначения должна быть загружена в MessagesController, иначе getInputPeer
        строит peer обычного чата вместо канала и сервер отвечает CHAT_ID_INVALID."""
        mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
        chat = mc.getChat(int(-target))
        if chat is None:
            try:
                chat = jclass("org.telegram.messenger.MessagesStorage").getInstance(acc).getChatSync(int(-target))
                if chat is not None:
                    mc.putChat(chat, True)
            except Exception:
                _fail(traceback.format_exc())
        if chat is not None:
            try:
                h = str(int(chat.access_hash))
                if getattr(self, "_hash_cache", None) != h:
                    self._hash_cache = h
                    self.set_setting("target_hash", h)  # запасной вариант, если группы нет в памяти
            except Exception:
                pass
        return chat

    def _input_peer(self, acc, target):
        chat = self._ensure_chat(acc, target)
        mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
        if chat is None:
            h = str(self.get_setting("target_hash", "")).strip()
            if h:
                p = jclass("org.telegram.tgnet.TLRPC$TL_inputPeerChannel")()
                p.channel_id = int(-target)
                p.access_hash = int(h)
                return p
        return mc.getInputPeer(int(target))

    def _input_channel(self, acc, target):
        # в слое 232 методы тем принимают InputPeer, а не InputChannel
        return self._input_peer(acc, target)

    def _ensure_topic(self, acc, dialog, target):
        real = self._title(acc, dialog, strict=True)
        title = (real or str(dialog))[:128]
        with self.lock:
            row = self.db.execute(
                "SELECT topic, title FROM topics WHERE acc=? AND dialog=? AND target=?",
                (acc, dialog, target)).fetchone()
        if row:
            if real and row["title"] != title:
                self._rename_topic(acc, dialog, target, row["topic"], title)
            return int(row["topic"])

        chat = self._ensure_chat(acc, target)
        if chat is None or not getattr(chat, "forum", False):
            self._warn("Deleted Saver: в группе назначения не включены темы")
            return None
        chan = self._input_channel(acc, target)

        # уже есть тема с таким названием (например, создана раньше) — используем её
        if self.get_setting("reuse_topics", True):
            found = self._find_topic(acc, target, title)
            if found:
                with self.lock:
                    self.db.execute(
                        "INSERT OR REPLACE INTO topics VALUES(?,?,?,?,?)", (acc, dialog, target, found, title))
                    self.db.commit()
                return found

        def make():
            r = _tl("TL_messages_createForumTopic")()
            r.peer = chan
            r.title = title
            r.random_id = random.getrandbits(62)
            return r

        resp, err = self._with_flood(acc, make)
        if err or resp is None:
            STATE["last_error"] = "createTopic: %s" % (err or "нет ответа (таймаут)")
            _log("createForumTopic error: %s" % err)
            self._warn("Deleted Saver: не удалось создать тему (%s)" % err)
            return None
        self._process(acc, resp)
        topic = self._topic_id_from(resp)
        if not topic:
            STATE["last_error"] = "createTopic: id темы не найден в ответе"
            _log("createForumTopic: topic id not found in response")
            return None
        with self.lock:
            self.db.execute("INSERT OR REPLACE INTO topics VALUES(?,?,?,?,?)", (acc, dialog, target, topic, title))
            self.db.commit()
        return topic

    def _forget_topic(self, acc, dialog, target):
        with self.lock:
            self.db.execute("DELETE FROM topics WHERE acc=? AND dialog=? AND target=?", (acc, dialog, target))
            self.db.commit()

    def _topic_alive(self, acc, target, topic):
        """Тема ещё существует? Если её удалили, сообщения молча уходят в General."""
        key = (acc, target, topic)
        now = time.time()
        if now - self._alive_ts.get(key, 0) < 15:
            return True
        try:
            peer = self._input_channel(acc, target)

            def make():
                r = _tl("TL_messages_getForumTopicsByID")()
                r.peer = peer
                lst = jclass("java.util.ArrayList")()
                lst.add(jclass("java.lang.Integer")(int(topic)))
                r.topics = lst
                return r

            resp, err = self._with_flood(acc, make)
            if err or resp is None:
                return True  # не знаем — не мешаем отправке
            for t in _jlist(getattr(resp, "topics", None)):
                if int(t.id) == int(topic):
                    if "Deleted" in str(t.getClass().getSimpleName()):
                        return False
                    self._alive_ts[key] = now
                    return True
            return False
        except Exception:
            _fail(traceback.format_exc())
            return True

    def _find_topic(self, acc, target, title):
        """Ищет в группе существующую тему с точно таким названием. 0 — не нашли."""
        try:
            chan = self._input_channel(acc, target)

            def make():
                r = _tl("TL_messages_getForumTopics")()
                r.peer = chan
                r.q = title
                r.offset_date = 0
                r.offset_id = 0
                r.offset_topic = 0
                r.limit = 100
                return r

            resp, err = self._with_flood(acc, make)
            if err or resp is None:
                _log("getForumTopics error: %s" % err)
                return 0
            want = title.strip().casefold()
            for t in _jlist(getattr(resp, "topics", None)):
                tt = getattr(t, "title", None)
                if tt is not None and str(tt).strip().casefold() == want:
                    return int(t.id)
        except Exception:
            _fail(traceback.format_exc())
        return 0

    def _rename_topic(self, acc, dialog, target, topic, title):
        chan = self._input_channel(acc, target)

        def make():
            r = _tl("TL_messages_editForumTopic")()
            r.peer = chan
            r.topic_id = int(topic)
            r.title = title
            r.flags |= 1
            return r

        resp, err = self._with_flood(acc, make)
        if err and "NOT_MODIFIED" not in err:
            _log("editForumTopic error: %s" % err)
            return
        if resp is not None:
            self._process(acc, resp)
        with self.lock:
            self.db.execute(
                "UPDATE topics SET title=? WHERE acc=? AND dialog=? AND target=?", (title, acc, dialog, target))
            self.db.commit()

    def _rename_scan(self, acc):
        if time.time() - self._rename_ts < 3:
            return
        self._rename_ts = time.time()
        target = self._target()
        if not target:
            return
        with self.lock:
            rows = self.db.execute(
                "SELECT acc, dialog, topic, title FROM topics WHERE target=?" + (" AND acc=?" if acc is not None else ""),
                (target, acc) if acc is not None else (target,)).fetchall()
        for r in rows:
            cur = (self._title(r["acc"], r["dialog"], strict=True) or "")[:128]
            if cur and cur != r["title"]:
                self._rename_topic(r["acc"], r["dialog"], target, r["topic"], cur)

    # ----- sending -----
    def _send(self, acc, target, topic, text):
        peer = self._input_peer(acc, target)

        def make():
            r = _tl("TL_messages_sendMessage")()
            r.peer = peer
            r.message = text
            r.random_id = random.getrandbits(62)
            r.no_webpage = True
            rt = _tl("TL_inputReplyToMessage")()
            rt.reply_to_msg_id = int(topic)
            rt.top_msg_id = int(topic)
            rt.flags |= 1
            r.reply_to = rt
            r.flags |= 1
            return r

        resp, err = self._with_flood(acc, make)
        if resp is not None and not err:
            STATE["sent"] += 1
            STATE["last_error"] = ""
            self._process(acc, resp)
        elif err:
            STATE["last_error"] = "send: %s" % err
        elif resp is None:
            STATE["last_error"] = "send: нет ответа (таймаут)"
            err = "TIMEOUT"
        return err

    # ───────────── медиа ─────────────
    def _media_worker(self):
        while True:
            try:
                job = self.mq.get(timeout=30)
            except queue.Empty:
                job = False
            if job is None:
                break
            try:
                if job:
                    # каждое скачивание — в своём потоке (до 3 одновременно), чтобы зависший файл не держал очередь
                    self.msem.acquire()
                    threading.Thread(target=self._fetch_wrap, args=(job,), daemon=True).start()
                self._media_sweep()
            except Exception:
                _fail(traceback.format_exc())

    def _fetch_wrap(self, job):
        try:
            self._fetch_media(job[0], job[1])
        except Exception:
            _fail(traceback.format_exc())
            self._mlog("ОШИБКА: " + STATE["last_error"])
        finally:
            self.msem.release()

    def _log_path(self):
        base = jclass("org.telegram.messenger.ApplicationLoader").applicationContext.getFilesDir().getAbsolutePath()
        return os.path.join(str(base), "deleted_saver_events.log")

    def _mlog(self, text):
        line = "%s %s" % (time.strftime("%d.%m %H:%M:%S"), text)
        self.mlog.append(line)
        try:
            path = self._log_path()
            if os.path.exists(path) and os.path.getsize(path) > 120000:
                with open(path, "r", encoding="utf-8") as f:
                    tail = f.readlines()[-300:]
                with open(path, "w", encoding="utf-8") as f:
                    f.writelines(tail)
            with open(path, "a", encoding="utf-8") as f:
                f.write(line + "\n")
        except Exception:
            pass

    def _media_wanted(self, rec):
        k = rec.get("kind")
        if not k or not self.get_setting("save_media", True):
            STATE["media_skip"] = "медиа выключено в настройках"
            return False
        if not self.get_setting("media_" + k, k in ("photo", "voice", "round")):
            STATE["media_skip"] = "тип «%s» выключен" % k
            return False
        if rec.get("size", 0) > MEDIA_MAX_MB * 1048576:
            STATE["media_skip"] = "больше %d МБ" % MEDIA_MAX_MB
            return False
        ok = self._passes(rec["acc"], rec["dialog"], rec["out"])
        if not ok:
            if rec["out"] and not self.get_setting("save_own", False):
                STATE["media_skip"] = "моё сообщение (включи «Мои сообщения»)"
            else:
                STATE["media_skip"] = "чат не проходит фильтры (тип чата / игнор / группа назначения)"
        return ok

    def _start_download(self, fl, mo, kind):
        if kind == "photo":
            FL = jclass("org.telegram.messenger.FileLoader")
            AU = jclass("org.telegram.messenger.AndroidUtilities")
            photo = mo.messageOwner.media.photo
            size = FL.getClosestPhotoSizeWithSize(photo.sizes, AU.getPhotoSize())
            loc = jclass("org.telegram.messenger.ImageLocation").getForPhoto(size, photo)
            fl.loadFile(loc, mo, "jpg", 1, 0)
        else:
            fl.loadFile(mo.getDocument(), mo, 1, 0)

    def _fetch_media(self, rec, mo):
        """Скачивает файл сообщения и кладёт копию в свою папку (на случай, если Telegram сотрёт его при удалении)."""
        tag_id = "%s #%s" % (rec["kind"], rec["mid"])
        if not self._media_wanted(rec):
            self._mlog("пропуск %s: %s" % (tag_id, STATE["media_skip"]))
            return
        self._mlog("старт %s%s" % (tag_id, " (моё)" if rec["out"] else ""))
        t0 = time.time()
        acc, kind = rec["acc"], rec["kind"]
        fl = jclass("org.telegram.messenger.FileLoader").getInstance(acc)
        msg = mo.messageOwner

        expected = 0
        try:
            if kind != "photo":
                expected = int(mo.getDocument().size or 0)
        except Exception:
            expected = 0

        def ready():
            # у своих исходящих файл лежит по attachPath, у чужих — в кэше Telegram;
            # файл считается готовым только когда его размер равен размеру в Telegram (иначе видео будет битым)
            try:
                ap = str(msg.attachPath or "")
                if ap and os.path.isfile(ap) and os.path.getsize(ap) > 0:
                    return ap
            except Exception:
                pass
            f = fl.getPathToMessage(msg)
            if f is not None and f.exists() and f.length() > 0:
                if expected and int(f.length()) < expected:
                    return None
                return str(f.getAbsolutePath())
            return None

        src = ready()
        if src is None:
            if not rec["out"]:
                self._start_download(fl, mo, kind)
            end = time.time() + (MEDIA_WAIT if not rec["out"] else 20)
            while src is None and time.time() < end:
                time.sleep(0.8)
                src = ready()
        if src is None:
            STATE["media_fail"] += 1
            STATE["last_error"] = "media: не скачалось (%s, id %s)" % (kind, rec["mid"])
            self._mlog("НЕ скачалось за %d с: %s" % (time.time() - t0, tag_id))
            return
        ext = os.path.splitext(src)[1] or {
            "photo": ".jpg", "voice": ".ogg", "round": ".mp4", "video": ".mp4"}.get(kind, "")
        tag = "%d_%d_%d_%d" % (acc, rec["chan"], rec["mid"], int(time.time()))
        dst = os.path.join(self.media_dir, tag + ext)
        shutil.copyfile(src, dst)
        if os.path.getsize(dst) != os.path.getsize(src):
            os.remove(dst)
            STATE["media_fail"] += 1
            STATE["last_error"] = "media: копия неполная (%s, id %s)" % (kind, rec["mid"])
            self._mlog("копия не совпала по размеру: %s" % tag_id)
            return
        # к этому моменту моё сообщение могло получить настоящий id
        mid = self.rekeyed.get((acc, rec["chan"], rec["mid"]), rec["mid"])
        with self.lock:
            cur = self.db.execute(
                "UPDATE msgs SET media_path=? WHERE acc=? AND chan=? AND mid=?", (dst, acc, rec["chan"], mid))
            self.db.commit()
        if cur.rowcount == 0:
            time.sleep(2)  # rekey мог не успеть — пробуем ещё раз
            mid = self.rekeyed.get((acc, rec["chan"], rec["mid"]), rec["mid"])
            with self.lock:
                self.db.execute(
                    "UPDATE msgs SET media_path=? WHERE acc=? AND chan=? AND mid=?", (dst, acc, rec["chan"], mid))
                self.db.commit()
        STATE["media_ok"] += 1
        self._mlog("готово %s: %d КБ за %.1f с" % (tag_id, os.path.getsize(dst) // 1024, time.time() - t0))

    def _schedule_delete(self, path, size):
        # файл нужен, пока Telegram его загружает; стираем с запасом
        delay = min(1800, 240 + (size / 1048576.0) * 30)
        with self.lock:
            self.to_delete.append((path, time.time() + delay))

    def _media_sweep(self):
        now = time.time()
        with self.lock:
            due = [p for p, t in self.to_delete if now >= t]
            self.to_delete = [(p, t) for p, t in self.to_delete if now < t]
        for p in due:
            try:
                os.remove(p)
            except Exception:
                pass
        if now - self._sweep_ts < 600:
            return
        self._sweep_ts = now
        try:
            self._buf_sweep()
        except Exception:
            _fail(traceback.format_exc())
        files = []
        for n in os.listdir(self.media_dir):
            p = os.path.join(self.media_dir, n)
            try:
                st = os.stat(p)
                files.append((st.st_mtime, st.st_size, p))
            except Exception:
                pass
        files.sort()
        total = sum(f[1] for f in files)
        for mtime, size, p in files:
            if now - mtime > MEDIA_TTL or total > MEDIA_CAP_MB * 1048576:
                try:
                    os.remove(p)
                    total -= size
                except Exception:
                    pass
            else:
                break

    def _topic_root(self, acc, target, topic):
        """MessageObject корня темы — Telegram строит его так же (TL_message + TopicCreate)."""
        mc = jclass("org.telegram.messenger.MessagesController").getInstance(acc)
        m = jclass("org.telegram.tgnet.TLRPC$TL_message")()
        m.message = ""
        m.id = int(topic)
        m.peer_id = mc.getPeer(int(target))
        m.action = jclass("org.telegram.tgnet.TLRPC$TL_messageActionTopicCreate")()
        m.date = int(time.time())
        m.dialog_id = int(target)
        mo = jclass("org.telegram.messenger.MessageObject")(int(acc), m, False, False)
        # без этого флага Telegram не ставит forum_topic в reply_to, и сообщение попадает в General
        mo.isTopicMainMessage = True
        return mo

    def _load_doc(self, row):
        blob = row["doc"]
        if not blob:
            return None
        SD = jclass("org.telegram.tgnet.SerializedData")
        sd = SD(jarray(jbyte)(bytes(blob)))
        doc = jclass("org.telegram.tgnet.TLRPC$Document").TLdeserialize(sd, sd.readInt32(False), False)
        # обнуляем серверные идентификаторы — Telegram загрузит файл заново из path
        doc.id = 0
        doc.access_hash = 0
        doc.dc_id = 0
        doc.file_reference = jarray(jbyte)([])
        doc.date = int(time.time())
        doc.thumbs = jclass("java.util.ArrayList")()
        try:
            doc.video_thumbs = jclass("java.util.ArrayList")()
        except Exception:
            pass
        return doc

    def _send_media(self, acc, target, topic, row, caption):
        path, kind = row["media_path"], row["kind"]
        root = self._topic_root(acc, target, topic)
        ev = threading.Event()
        box = {}

        def ui():
            try:
                SMH = jclass("org.telegram.messenger.SendMessagesHelper")
                if kind == "photo":
                    AI = jclass("org.telegram.messenger.AccountInstance").getInstance(int(acc))
                    SMH.prepareSendingPhoto(AI, path, None, int(target), root, root, None, caption,
                                            None, None, None, 0, None, True, 0, 0, None)
                else:
                    doc = self._load_doc(row)
                    if doc is None:
                        box["e"] = "нет данных документа"
                        return
                    p = jclass("org.telegram.messenger.SendMessagesHelper$SendMessageParams")()
                    p.peer = int(target)
                    p.document = doc
                    p.path = path
                    p.caption = caption
                    p.replyToMsg = root
                    p.replyToTopMsg = root
                    # p.notify в Python перекрывается методом Object.notify() — ставим поле через рефлексию
                    p.getClass().getField("notify").setBoolean(p, True)
                    SMH.getInstance(int(acc)).sendMessage(p)
            except Exception:
                box["e"] = traceback.format_exc()
            finally:
                ev.set()

        run_on_ui_thread(ui)
        ev.wait(30)
        if "e" in box:
            _fail(box["e"])
            STATE["last_error"] = "media send: " + str(box["e"]).strip().splitlines()[-1][:200]
            return "MEDIA_ERROR"
        return None

    def _forward(self, acc, dialog, text, row=None, claim=None, claim_delay=0):
        target = self._target()
        if not target:
            return
        if claim and claim_delay:
            time.sleep(claim_delay)  # у устройства без копии из буфера: даём «хозяину» копии отправить первым
        if claim and not _relay_claim(claim):
            self._mlog("пропуск %s: уже отправило другое устройство" % claim)
            return
        self._ensure_chat(acc, target)
        path = None
        if row is not None:
            try:
                if row["media_path"] and os.path.exists(row["media_path"]):
                    path = row["media_path"]
            except Exception:
                path = None
        for _attempt in range(2):
            topic = self._ensure_topic(acc, dialog, target)
            if not topic:
                return
            if not self._topic_alive(acc, target, topic):
                _log("topic %s deleted, recreating" % topic)
                self._forget_topic(acc, dialog, target)
                topic = self._ensure_topic(acc, dialog, target)
                if not topic:
                    return
            retry = False
            rest = text
            if path:
                try:
                    is_round = row["kind"] == "round"
                except Exception:
                    is_round = False
                if is_round:
                    # у кружков не бывает подписи — заголовок идёт отдельным сообщением перед файлом
                    for chunk in _chunks(text):
                        if self._send(acc, target, topic, chunk):
                            break
                    cap = ""
                    rest = ""
                else:
                    cap = text if len(text) <= 1000 else text[:997] + "…"
                merr = self._send_media(acc, target, topic, row, cap)
                if not merr:
                    STATE["media_sent"] += 1
                    try:
                        self._schedule_delete(path, os.path.getsize(path))
                    except Exception:
                        pass
                    if not is_round:
                        rest = "" if len(text) <= 1000 else text
                    path = None
                # при ошибке — отправим хотя бы текст
            for chunk in (_chunks(rest) if rest else []):
                err = self._send(acc, target, topic, chunk)
                if err:
                    _log("send error: %s" % err)
                    if "TOPIC" in err:  # тему удалили — пересоздаём
                        with self.lock:
                            self.db.execute(
                                "DELETE FROM topics WHERE acc=? AND dialog=? AND target=?", (acc, dialog, target))
                            self.db.commit()
                        retry = True
                    else:
                        self._warn("Deleted Saver: ошибка отправки (%s)" % err)
                    break
            if not retry:
                return
