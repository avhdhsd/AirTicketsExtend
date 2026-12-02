# -*- coding: utf-8 -*-

#注：deepseek帮查代码时会自作主张给代码添一大堆没什么用的注释
import sys
import os
import json
import copy
import random
import re
import ast
import gc
import hashlib
import threading
import time as t
from pathlib import Path
from collections import deque

import pygame


# 0. 常量与全局开关

BASE_DIR = Path(__file__).resolve().parent
SMOKE_TEST = "--smoke" in sys.argv

RESET_ON_DLC_END = False

# 限时输入的显示刷新间隔（毫秒）
TIMER_REFRESH_MS = 100

# 限时输入开始前的反应宽限（秒）：宽限内不计时
# 它同时保证即使玩家完全不按键，限时输入也一定会超时返回。
REACTION_GRACE_S = 1.5

FPS = 60

# 模块级可变状态（由 load_all() 初始化）
data = {}          # load.json       —— 玩家存档
sec_data = {}      # data.json       —— 道具/战斗/敌人/商店/成就
trd_data = {}      # chapterN.json   —— 当前章节剧本
item_data = []     # sec_data["items"] 的快捷引用

bag = None
player = None
game = None


class PlayerDied(Exception):
    """
    玩家在战斗中阵亡。
    用异常而不是"返回标志位"来中断战斗：死亡可能发生在任意深度
    （main_fight / limit_fight / 八面体结算 / 偷袭结算），
    异常能让调用栈自动回到 Battle.fight() 的捕获点。
    """


def log(*args):
    if SMOKE_TEST:
        print("[smoke]", *args)


# ============================================================================
# 1. 存档 / 剧本装载（容错版）
# ============================================================================

def _strip_json_comments(text):
    """去掉 JSON 里的 // 行注释，但跳过字符串内部的 //（例如 "http://"）。"""
    out = []
    i, n = 0, len(text)
    in_str = False
    quote = ""
    while i < n:
        ch = text[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == quote:
                in_str = False
            i += 1
            continue
        if ch in "\"'":
            in_str = True
            quote = ch
            out.append(ch)
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            while i < n and text[i] not in "\r\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _load_json_lenient(path):
    raw = Path(path).read_text(encoding="utf-8")
    try:
        return json.loads(raw)
    except json.JSONDecodeError as first_err:
        cleaned = _strip_json_comments(raw)
        cleaned = re.sub(r",(\s*[}\]])", r"\1", cleaned)
        try:
            return json.loads(cleaned)
        except json.JSONDecodeError:
            raise first_err


def load_chapter(chapter_no, warn=True):
    """
    章节剧本容错装载。

    优先级：
      1) 存档里的显式章节文件（load.json 的 "chapter_file" 字段）
         —— 供测试/调试章节使用，不必污染 chapterN.json
      2) chapterN.json -> chapterN.txt -> chapterN

    原版只认 chapter2.json，而磁盘上第二章其实是 chapter2.txt（且带 // 注释），
    切到第二章必然 FileNotFoundError —— 这里一并解决。
    """
    explicit = data.get("chapter_file") if isinstance(data, dict) else None
    if explicit:
        ep = BASE_DIR / str(explicit)
        if ep.exists():
            try:
                d = _load_json_lenient(ep)
                if isinstance(d, dict) and "story" in d:
                    if warn:
                        print(f"[提示] 按存档指定加载章节文件：{explicit}")
                    return d
            except Exception as e:                      # noqa: BLE001
                if warn:
                    print(f"[警告] 指定章节 {explicit} 解析失败：{e}")
        elif warn:
            print(f"[警告] 存档指定的章节文件不存在：{explicit}")

    for name in (f"chapter{chapter_no}.json", f"chapter{chapter_no}.txt", f"chapter{chapter_no}"):
        p = BASE_DIR / name
        if not p.exists():
            continue
        try:
            d = _load_json_lenient(p)
        except Exception as e:                      # noqa: BLE001
            if warn:
                print(f"[警告] {name} 解析失败：{e}")
            continue
        if isinstance(d, dict) and "story" in d:
            if warn and name != f"chapter{chapter_no}.json":
                print(f"[提示] 第二章剧本已从 {name} 载入（含注释/容错解析）")
            return d
    if warn:
        print(f"[警告] 找不到可用的 chapter{chapter_no} 剧本，回退到第一章")
    if chapter_no == 1:
        raise FileNotFoundError("chapter1.json 缺失，无法启动")
    return load_chapter(1, warn=False)


def load_all():
    """装载 存档 + 游戏数据 + 章节剧本，返回 (data, sec_data, trd_data)。"""
    global data, sec_data, trd_data, item_data
    data = _load_json_lenient(BASE_DIR / "load.json")
    sec_data = _load_json_lenient(BASE_DIR / "data.json")
    item_data = sec_data["items"]
    trd_data = load_chapter(int(data.get("chapter", 1)))
    return data, sec_data, trd_data


def reload_save():
    """重新读取 load.json（用于 DLC 结束后的状态复位）。"""
    global data
    data = _load_json_lenient(BASE_DIR / "load.json")
    return data


def reset_to_initial():
    """
    把 load.json 复位成 initial_load.json。
    原版用全局 data 覆盖 load.json 会保留战斗中的临时状态（HP/背包），
    这里改成从 initial_load.json 复制，语义才是"新的游戏"。
    """
    init = _load_json_lenient(BASE_DIR / "initial_load.json")
    # 新游戏时清空跨剧情记录（records 存在 load.json 里，随存档走）
    if not isinstance(init.get(RECORDS_KEY), list):
        init[RECORDS_KEY] = []
    (BASE_DIR / "load.json").write_text(
        json.dumps(init, indent=4, ensure_ascii=False), encoding="utf-8")
    return init


def make_bag_from_save():
    global bag
    bag = Bag()
    return bag


# ============================================================================
# 2. Pump：统一的事件泵 / 帧刷新 / 计时 / 图像缓存
# ============================================================================

class Pump:
    """
    全程序**唯一**的事件与帧刷新出口。

    解决的问题
    ----------
    原版有 9 处 pygame.event.get() 分散在各层 while 循环里，
    彼此争抢同一个事件队列；再叠加 4 处 pygame.event.clear()，
    玩家提前敲下的按键会被直接丢弃 —— 这是"限时输入按了没反应"的根因。

    本类做法：
      * 所有需要事件的代码统一走 next_event() / poll_events()
      * 非轮询期间到达的事件不会丢，缓存进 self._cache
      * sleep() 期间照常刷新画面并响应 QUIT
    """

    def __init__(self, game_obj, fps=FPS):
        self.game = game_obj
        self.fps = fps
        self.clock = pygame.time.Clock()
        self._cache = deque()
        self._font_cache = {}
        self._text_surface_cache = {}
        self._text_state = {}
        self._bg_state = {}
        self._max_text_cache = 4000
        self.logic_time_ms = 0        # 用于"现实时间每 5 秒变化一次"这类效果
        self.script = None            # --smoke 用的脚本化输入，正常运行恒为 None

    # ---- 脚本化输入（仅自检使用，正常运行不生效） ----
    def inject_script(self, seq=None):
        """
        无头自检时，直接向输入循环注入按键，绕过真实事件队列。
        返回 None 表示本帧无注入按键，此时调用方走正常 next_event()。
        """
        if self.script is None:
            return None
        while self.script:
            ch = self.script.pop(0)
            if not ch:                       # 空串表示"本帧无输入"，用于观察中间态
                return None
            if ch == "\r":
                key = pygame.K_RETURN
            elif ch == "\b":
                key = pygame.K_BACKSPACE
            else:
                key = ord(ch.lower())
            return pygame.event.Event(pygame.KEYDOWN, key=key, unicode=ch)
        return None

    # ---- 事件 ----
    def poll_events(self):
        """非阻塞取事件：先给缓存里的事件（它们在等的人之前就到了），再去队列取。"""
        if self._cache:
            evs = list(self._cache)
            self._cache.clear()
            evs.extend(self._poll_queue())
            return evs
        return self._poll_queue()

    def _poll_queue(self):
        evs = pygame.event.get()
        hands = [e for e in evs if e.type == pygame.QUIT]
        if hands:
            self._handle_quit()
        return evs

    def next_event(self, accept=lambda e: True, bound_ms=None):
        """
        阻塞直到出现一个满足 accept 的事件；其余事件留在缓存里不丢。

        bound_ms  等待上限（毫秒）。传入它就不会"无限期睡死" —— 限时输入必须
                  传一个上限，否则玩家不按键时超时判定永远不会被检查
                  （这正是旧 get_input_line 的致命缺陷：超时只在按键到达时才生效）。
        """
        deadline = None
        if bound_ms is not None:
            deadline = t.perf_counter() + max(0.0, bound_ms) / 1000.0
        while True:
            while self._cache:
                ev = self._cache.popleft()
                if accept(ev):
                    return ev
            evs = self._poll_queue()
            self._cache.extend(evs)
            if evs:
                continue
            # 没有新事件时也要保持画面存活（限时输入期间倒计时必须可见）
            self.game.update()
            if deadline is None:
                self.sleep_ms(4)
                continue
            remain_ms = (deadline - t.perf_counter()) * 1000.0
            if remain_ms <= 0:
                return None
            # 有限等待。注意：这里刻意用 sleep + 下一轮 get() 的轮询，
            # 而不用 pygame.event.wait(timeout) —— 在 SDL dummy 驱动（无头自检）
            # 下 wait() 的超时参数不可靠，会永久阻塞。
            self.sleep_ms(min(remain_ms, 8.0))

    def defer(self, events):
        """把暂不处理的事件放回缓存，交给后续流程。"""
        self._cache.extend(events)

    def _handle_quit(self):
        pygame.quit()
        sys.exit(0)

    def frame(self, clear=True, draw=True):
        """推进一帧：清图层 -> 重绘文本框 -> blit -> flip -> tick。"""
        if clear:
            self.game.clear_layer()
        if draw and not self.game.text_box_hidden:
            tr = self.game.text_reader
            if tr is not None:
                self._draw_box(tr.box1, "box1")
                self._draw_box(tr.box2, "box2")
                self._draw_box(tr.box3, "box3")
        self.game._update_screen()
        # tick 同时限帧并推进逻辑时钟
        dt = self.clock.tick(self.fps)
        self.logic_time_ms += dt
        return dt

    def _draw_box(self, box, key):
        """
        每帧都必须调用：layers 每帧会被 clear_layer() 清空，必须重新登记。
        真正的省算力之处在 ScrollableTextBox.draw 内部的文字 Surface 缓存
        （文字未变就不重复 font.render），而不是跳过整个绘制。

        历史上这里曾写成"内容未变就 return"，结果从第 2 帧起画面全黑 ——
        因为图层登记也一起被跳过了。
        """
        box.draw(self.game.screen, self.game.layers, self.game.images)
        self._text_state[key] = (len(box.raw_text), len(box.raw_text_colors))

    def invalidate(self, key=None):
        if key is None:
            self._text_state.clear()
        else:
            self._text_state.pop(key, None)

    def sleep(self, seconds):
        """取代 t.sleep()：过场等待期间画面仍刷新、退出仍可响应。"""
        end = t.perf_counter() + max(0.0, float(seconds))
        while True:
            remain = end - t.perf_counter()
            if remain <= 0:
                return
            self.frame()
            if remain > 0.005:
                self.sleep_ms(min(remain * 1000.0, 8.0))

    def sleep_ms(self, ms):
        if ms > 0:
            pygame.time.wait(int(ms))

    # ---- 计时 ----
    @staticmethod
    def now_ms():
        return pygame.time.get_ticks()

    # ---- 字体与文本缓存 ----
    def font(self, path, size):
        key = (path, size)
        f = self._font_cache.get(key)
        if f is None:
            f = pygame.font.Font(path, size) if path else pygame.font.Font(None, size)
            self._font_cache[key] = f
        return f

    def text_surface(self, font, text, color):
        key = (id(font), text, color)
        surf = self._text_surface_cache.get(key)
        if surf is None:
            if len(self._text_surface_cache) > self._max_text_cache:
                self._text_surface_cache.clear()
            surf = font.render(text, True, color)
            self._text_surface_cache[key] = surf
        return surf

    def background(self, path):
        """背景图加载一次并缓存（原版每次构造文本框都重新 load）。"""
        surf = self._bg_state.get(path)
        if surf is None:
            surf = pygame.image.load(path).convert_alpha()
            self._bg_state[path] = surf
        return surf


def safe_gc():
    if gc.collect() > 0:  # 仅当有垃圾可回收时执行
        pass


# ---- 便捷函数：让各处不再直接碰 pygame.event ----

def poll_events():
    return game.pump.poll_events()


def next_event(accept=lambda e: True, bound_ms=None):
    """
    取下一个满足 accept 的事件。
    bound_ms 为等待上限（毫秒），到点返回 None；不传则一直等到有事件为止。
    """
    return game.pump.next_event(accept, bound_ms=bound_ms)


def wait_for_click():
    """
    等待"继续"的一次确认。

    触发方式（需求：所有需要点击触发的文本，也能用键盘触发）：
      * 鼠标左键点击
      * 空格
      * 回车

    注意：先检查缓存 —— 玩家在上一段文字显示期间就按下/点下的内容不会丢。
    """
    ev = next_event(lambda e: (
        e.type == pygame.MOUSEBUTTONDOWN
        or (e.type == pygame.KEYDOWN and e.key in (pygame.K_SPACE, pygame.K_RETURN))
    ))
    if ev is None:
        return pygame.mouse.get_pos()
    if ev.type == pygame.MOUSEBUTTONDOWN:
        return getattr(ev, "pos", pygame.mouse.get_pos())
    return pygame.mouse.get_pos()


def sleep(seconds):
    game.pump.sleep(seconds)


# ============================================================================
# 3. 文本工具函数（逻辑与原版一致）
# ============================================================================

def get_dict(data, key, default):
    if isinstance(data, dict):
        return data.get(key, default)
    elif isinstance(data, list):
        for item in data:
            if isinstance(item, dict) and key in item:
                return item[key]
    return default


def extract_end_num(s):
    """
    取字符串末尾的整数（可带正负号）。

    注意：符号与数字之间允许有空格。脚本里的写法是 "/health - 10"（有空格），
    而旧正则 `([-+]?\\d+)$` 匹配不到这种写法里的负号，会把它读成 +10 —— 也就是
    把"扣血"当成"回血"。这正是剧本里那些 [HP-10] 的扣血一直在给玩家加血的原因。
    """
    match = re.search(r'([-+]?\s*\d+)\s*$', s)
    if not match:
        return None
    return int(match.group().replace(" ", ""))


def extract_end_float(s):
    match = re.search(r'([-+]?\d+\.\d+)$', s)
    return float(match.group()) if match else None


def extract_end_list(s):
    pattern = r'\[.*\]$'
    match = re.search(pattern, s, re.DOTALL)
    if not match:
        return None
    try:
        result = ast.literal_eval(match.group())
        return result if isinstance(result, list) else None
    except (SyntaxError, ValueError):
        return None


def get_substring(input_str):
    stripped = input_str.rstrip()
    last_space_idx = stripped.rfind(' ')
    if last_space_idx == -1:
        return stripped
    return stripped[last_space_idx + 1:]


def remove_substring(input_str):
    stripped = input_str.rstrip()
    last_space_idx = stripped.rfind(' ')
    if last_space_idx == -1:
        return ""
    return stripped[:last_space_idx]


def generate_weighted_string(weights, n):
    if not isinstance(weights, dict) or len(weights) == 0:
        raise ValueError("权重必须是一个非空字典")
    if not isinstance(n, int) or n < 0:
        raise ValueError("长度n必须是非负整数")
    characters = list(weights.keys())
    char_weights = list(weights.values())
    return ''.join(random.choices(characters, weights=char_weights, k=n))


# ---- 跨剧情记录（存在 load.json 的 records 字段，如 ["v200","v23121"]） ----

RECORDS_KEY = "records"


def records_list():
    """取记录列表（首次访问时自动补空列表，兼容旧存档）。"""
    rec = data.get(RECORDS_KEY)
    if not isinstance(rec, list):
        rec = []
        data[RECORDS_KEY] = rec
    return rec


def has_record(tag):
    return str(tag) in records_list()


def add_record(tag):
    """打点；已存在则跳过（幂等）。返回是否新增。"""
    tag = str(tag)
    rec = records_list()
    if tag in rec:
        return False
    rec.append(tag)
    return True


def save_records():
    """把记录写回 load.json（只更新 records 字段，不动其他存档内容）。"""
    try:
        path = BASE_DIR / "load.json"
        cur = _load_json_lenient(path)
        if not isinstance(cur, dict):
            cur = {}
        cur[RECORDS_KEY] = list(records_list())
        path.write_text(json.dumps(cur, indent=4, ensure_ascii=False), encoding="utf-8")
        return True
    except Exception as e:                      # noqa: BLE001
        print(f"[警告] 记录写入 load.json 失败：{e}")
        return False


def cond_ok(cond):
    """
    统一条件求值器。支持：

      v200       记录列表里有 "v200"
      i27        背包里有 27 号道具
      a35        攻击力 >= 35
      h240       血量 >= 240
      m100       CM币 >= 100
      c50        CM币 >= 50（"付得起"）
      !c50       取反 -> CM币 < 50（"付不起"，剧本里就是这么用的）
      i10|!c25   或；也支持 & （与）；! 可作用于任意子条件
      纯数字      语义未定（剧本里只有 546 一处），一律返回 False，避免误伤

    说明：c/a/h/m 采用"阈值比较(>=)"而不是"相等"。剧本里 !c50 / !c1 的
    分支文本分别是"你没有足够的CM币"和"你甚至没有硬币"，只有"付不起(<)"
    才讲得通；att35 也是"达到 35 就能过"。
    """
    if not isinstance(cond, str):
        return False
    cond = cond.strip()
    if not cond:
        return False

    # 先按操作符分割，再逐段处理 —— 否则 "!i30&!c25" 里的 ! 会被
    # 错误地当成作用在整个表达式上（把 & 夹在两个 ! 之间时结果会翻转）。
    if "|" in cond:
        return any(cond_ok(x) for x in cond.split("|"))
    if "&" in cond:
        return all(cond_ok(x) for x in cond.split("&"))

    neg = False
    while cond.startswith("!"):
        neg = not neg
        cond = cond[1:].strip()
    if not cond:
        return False

    head = cond[0]
    num = extract_end_num(cond)

    if head in ("v", "r"):
        # v 记录（r 是历史写法，一并兼容）
        res = cond in records_list()
    elif head == "i":
        res = num is not None and num in bag.items
    elif head == "a":
        res = num is not None and player.att >= num
    elif head == "h":
        res = num is not None and player.hp >= num
    elif head in ("m", "c"):
        res = num is not None and player.money >= num
    else:
        # 纯数字（如 "546"）：语义未定，保守返回 False
        res = False

    return (not res) if neg else res


def ids_match(a, b):
    """道具 id 兼容 int / str 两种写法（data.json 与商店里混用）。"""
    try:
        return int(a) == int(b)
    except (TypeError, ValueError):
        return a == b


def line_color_prefix(raw_line):
    for p in ("/y", "/b", "/r"):
        if raw_line.startswith(p):
            return p
    return ""


# ---- 键位映射（不依赖 K_a..K_z 这些常量是否存在，跨 pygame 版本更稳） ----

def _build_key_map():
    km = {}
    for ch in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
        km[ord(ch.lower())] = ch
    for i in range(10):
        km[ord('0') + i] = str(i)
    for i in range(10):
        try:
            km[pygame.K_KP0 + i] = str(i)
        except AttributeError:
            pass
    try:
        km[pygame.K_KP_ENTER] = "\r"
    except AttributeError:
        pass
    km[pygame.K_RETURN] = "\r"
    km[pygame.K_BACKSPACE] = "\b"
    km[pygame.K_ESCAPE] = "\x1b"
    return km


KEY_MAP = _build_key_map()


# ============================================================================
# 4. ScrollableTextBox（渲染改为走缓存，行为不变）
# ============================================================================

class ScrollableTextBox:
    def __init__(self, image_path, x, y, font_path=None, font_size=24,
                 text_color=(255, 255, 255), border_width=0, border_color=(255, 255, 255), layer=0):
        self.layer = layer
        self.bg_image = game.pump.background(image_path) if game is not None else pygame.image.load(image_path).convert_alpha()
        self.rect = self.bg_image.get_rect(topleft=(x, y))
        self.width, self.height = self.rect.size

        # 字体缓存化：原版每次新建文本框都会重新 Font()
        self.font_path = font_path
        self.font_size = font_size
        self.font = (game.pump.font(font_path, font_size) if game is not None
                     else (pygame.font.Font(font_path, font_size) if font_path else pygame.font.Font(None, font_size)))
        self.default_text_color = text_color
        self.yellow_text_color = (255, 255, 0)
        self.red_text_color = (255, 0, 0)
        self.blue_text_color = (0, 0, 255)
        self.border_width, self.border_color = border_width, border_color

        # 核心文本存储：原始文本行 + 对应颜色（允许空字符串）
        self.raw_text = []
        self.raw_text_colors = []
        # 动态块：raw_text[_marker_idx:] 由 replace_last 负责维护。
        # 用"位置"而不是"行内容/行数"来界定，才不会因为折行、清屏、
        # 或多次调用之间的状态残留而误删历史文本（这是本项目踩过的坑）。
        self._marker_idx = 0
        self._dynamic_lines = []
        # 本框已渲染过的文字 Surface（文字+颜色 -> Surface），跨帧复用
        self._text_surface_cache = {}

        # 文本排版参数（完全保留原有配置）
        self.line_height = self.font.size("Tg")[1]
        self.border_avoid_top = 10
        self.border_avoid_bottom = 30
        self.text_right_shift = 15
        self.text_down_shift = 20

        self.text_area_height = self.height - self.border_avoid_top - self.border_avoid_bottom
        self.max_visible_lines = self.text_area_height // self.line_height

    def add_text(self, text_lines, update=False, keep_overflow=False):
        max_text_width = self.width - 2 * self.text_right_shift
        lines = text_lines if isinstance(text_lines, list) else [text_lines]
        wraped_lines = []
        wraped_colors = []

        for line in lines:
            line_str = str(line)
            if line_str.startswith('/y'):
                content, color = line_str[2:], self.yellow_text_color
            elif line_str.startswith('/b'):
                content, color = line_str[2:], self.blue_text_color
            elif line_str.startswith('/r'):
                content, color = line_str[2:], self.red_text_color
            else:
                content, color = line_str, self.default_text_color
            if not content:
                wraped_lines.append(content)
                wraped_colors.append(color)
                continue

            start = 0
            str_len = len(content)
            while start < str_len:
                chunk = content[start:]
                chunk_w = self.font.size(chunk)[0]
                if chunk_w <= max_text_width:
                    wraped_lines.append(chunk)
                    wraped_colors.append(color)
                    break
                low, high, best = 1, len(chunk), 1
                while low <= high:
                    mid = (low + high) // 2
                    if self.font.size(chunk[:mid])[0] <= max_text_width:
                        best = mid
                        low = mid + 1
                    else:
                        high = mid - 1
                wraped_lines.append(chunk[:best])
                wraped_colors.append(color)
                start += best

        total_lines = len(self.raw_text) + len(wraped_lines)
        if total_lines > self.max_visible_lines:
            if keep_overflow:
                # 只保留能显示的部分，不动已有内容（in-place，避免外部持有的引用失效）
                keep = max(0, self.max_visible_lines - len(self.raw_text))
                del wraped_lines[keep:]
                del wraped_colors[keep:]
            else:
                self.raw_text.clear()
                self.raw_text_colors.clear()
        self.raw_text.extend(wraped_lines)
        self.raw_text_colors.extend(wraped_colors)
        if update:
            game.update()

    def delete_last_char(self):
        """删除最后一个字符，空行不会被自动移除（空字符串合法存在）"""
        if self.raw_text:
            self.raw_text[-1] = self.raw_text[-1][:-1]

    def delete_last_line(self):
        if self.raw_text:
            self.raw_text.pop()
            self.raw_text_colors.pop()

    def last_line(self):
        return self.raw_text[-1] if self.raw_text else None

    def replace_last(self, raw_lines):
        """
        用 raw_lines（带 /y /b /r 前缀的原始行）替换掉当前"动态块"。
        动态块 = raw_text[self._marker_idx:]，完全由本方法负责增删，
        因此无论折行、清屏还是跨多次调用，都不会误删标记之前的正文/提示。
        """
        if not isinstance(raw_lines, list):
            raw_lines = [raw_lines]
        # 精确回退到标记位置
        del self.raw_text[self._marker_idx:]
        del self.raw_text_colors[self._marker_idx:]
        # keep_overflow=True：动态块超行时按"丢掉多余动态行"处理，
        # 绝不触发 add_text 的"整框清空"（那会把正文基线一起清掉）
        self.add_text(raw_lines, keep_overflow=True)
        self._dynamic_lines = list(raw_lines)

    def drop_dynamic(self):
        """撤掉动态行（例如输入结束后的倒计时行）。"""
        self.replace_last([])

    def clear_text(self, keep_last=0):
        keep_last = max(0, keep_last)
        self.raw_text = self.raw_text[-keep_last:] if keep_last else []
        self.raw_text_colors = self.raw_text_colors[-keep_last:] if keep_last else []

    def truncate_to(self, n):
        """
        删除末尾 n 个原始行，并把动态块重置到新的末尾。
        输入回显用它建立"确定性基线"：把将被自己重绘的提示行先摘掉。
        """
        if n > 0:
            self.raw_text = self.raw_text[:-n]
            self.raw_text_colors = self.raw_text_colors[:-n]
        self._marker_idx = len(self.raw_text)
        self._dynamic_lines = []

    def _wrap_text(self, new_lines, new_colors, reset=False):
        """保留原有空接口，兼容旧代码调用"""
        pass

    def handle_events(self, event):
        """保留原有空接口，兼容旧代码调用"""
        pass

    def draw(self, surface, layers, game_images):
        bg_key = f"tb_bg_{id(self)}"
        game_images[bg_key] = self.bg_image
        layers.setdefault(self.layer, []).append((bg_key, self.rect.topleft))

        if self.border_width:
            border_key = f"tb_bd_{id(self)}"
            if border_key not in game_images:
                surf = pygame.Surface((self.width, self.height), pygame.SRCALPHA)
                pygame.draw.rect(surf, self.border_color, (0, 0, self.width, self.height), self.border_width)
                game_images[border_key] = surf
            layers[self.layer].append((border_key, self.rect.topleft))

        text_layer = self.layer + 1
        layers.setdefault(text_layer, [])
        for i, (line, color) in enumerate(zip(self.raw_text, self.raw_text_colors)):
            y = self.rect.y + self.border_avoid_top + self.text_down_shift + i * self.line_height
            x = self.rect.x + self.text_right_shift
            if y + self.line_height > self.rect.y + self.height - self.border_avoid_bottom:
                break
            # 文本 Surface 走本框持续性缓存：同样的(文字,颜色)不重复 font.render。
            # 注意：图层登记必须每帧都做（layers 每帧会被清空），只有
            #       "文字是否变化 -> 是否重新 render" 才走缓存。
            text_surf = self._text_surface_cache.get((line, color))
            if text_surf is None:
                if len(self._text_surface_cache) > 4000:
                    self._text_surface_cache.clear()
                text_surf = (game.pump.text_surface(self.font, line, color)
                             if game is not None else self.font.render(line, True, color))
                self._text_surface_cache[(line, color)] = text_surf
            text_key = f"tb_txt_{id(self)}_{i}"
            game_images[text_key] = text_surf
            layers[text_layer].append((text_key, (x, y)))


# ============================================================================
# 5. 实时文本输入（非阻塞核心）
# ============================================================================

class TextInput:
    """
    非阻塞文本输入。

    与旧 get_input_line 的关键差别
    ------------------------------
    * 不再自己 pygame.event.get()，改为从唯一事件源 next_event() 取
    * 不再 pygame.event.clear()，玩家提前敲的键会正常生效
    * 倒计时用 get_ticks() 推算，**计时起点是提示出现的那一刻**，
      与"限时攻击"的语义一致；玩家来不及反应也不会被额外惩罚（见下）
    * 倒计时只在玩家开始输入后才显示，避免"还没看懂就开始掉时间"的焦虑
    * 按键即时回显，剩余时间以纯文本倒计时原地刷新（按需求不使用颜色）

    关于两种计时起点的取舍（重要）
    ------------------------------
    若从"第一次按键"起算（本文件早期版本的做法），会出现一个致命问题：
    玩家完全不按键时计时永不开始 → 超时判定永不触发 → 输入循环永久阻塞。
    因此这里改为从提示出现起算，并在提示后给一段固定的反应宽限
    （REACTION_GRACE_S），宽限结束后才开始真正倒计时。
    """

    def __init__(self, n, valid_chars, allow_short=False, time_limit_s=None,
                 prompt=None, echo=None, keep_prompt_on_submit=True, prompt_capture=1,
                 echo_color=None, timer_box=None):
        # keep_prompt_on_submit=True（默认，与原版观感一致）：
        #   提交后提示行保留，框内是"提示 + 提交内容"。
        # False：提示行被本次输入消费掉，框内只留提交内容。
        self.keep_prompt_on_submit = keep_prompt_on_submit
        # prompt_capture：把文本框末尾多少行视为"本次输入的提示行"。
        # 只接管末尾这几行，前面已经积累的正文/剧情历史完全不受影响
        # （早期实现把整个框内容都当成提示，导致每帧重复渲染全部历史，
        #   也会在提交后把历史行一并吃掉）。
        self.prompt_capture = max(0, int(prompt_capture))
        # echo_color：输入回显与提交内容的颜色标记（None=默认白色）。
        # 原版只有【限时攻击】的输入用黄色（"/y" 是"这是限时攻击"的视觉信号），
        # 普通选项输入与常规战斗攻击都是白色 —— 不要一律刷成黄色。
        self.echo_color = echo_color or ""
        self.n = n
        self.valid_chars = set(valid_chars)
        self.allow_short = allow_short
        self.time_limit_s = time_limit_s
        self.prompt = prompt or ""
        self.echo = echo
        self.input_str = ""
        # 输入期间需要常驻显示的提示行（从 echo 现有内容快照而来）
        self.prompt_lines = []
        self.prompt_colors = []
        self.prompt_prefix = ""
        self.timer_probe = []      # 已渲染过的倒计时文本（调试/自检用）
        # timer_box：倒计时单独显示在哪个文本框（默认 None = 跟在输入回显后面）。
        # 需求：限时输入的倒计时统一显示到"下方提示文本框"，
        # 这样主文本框只负责"提示 + 输入回显"，倒计时不会被分页挤掉。
        self.timer_box = timer_box
        self._timer_anchored = False

    def _echo_lines(self):
        """回显行：提示行(带原色) + 输入行(按 echo_color)。输入过长时保留可见尾部。"""
        line = self.echo_color + self.input_str
        if self.echo is not None:
            box = self.echo
            max_w = box.width - 2 * box.text_right_shift
            if box.font.size(line)[0] > max_w:
                tail = self.input_str[-8:]
                line = "…" + tail
                while tail and box.font.size(line)[0] > max_w:
                    tail = tail[1:]
                    line = "…" + tail
        return list(self.prompt_lines) + [line]

    def _mark_echo(self):
        """把当前回显写入文本框（replace_last 会维护好动态块与其位置标记）。"""
        if self.echo is None:
            return
        self.echo.replace_last(self._echo_lines())

    # ---- 内部：倒计时那一行动态行 ----
    def _timer_text(self, remain):
        # 倒计时本身是"限时攻击"的附随提示，但按需求不再使用颜色，
        # 只保留文字（数值仍然实时刷新）。
        return f"剩余时间 {remain:4.1f} 秒"

    def _show_wait(self, remain, input_str=None):
        """
        同时刷新"提示+输入回显"与"倒计时"。

        若指定了 timer_box，倒计时改为显示在【下方提示文本框】里：
            - 主文本框：提示行 + 输入回显（不含倒计时）
            - 提示框  ：仅一行倒计时，独立动态块，输入结束即撤掉
        """
        if self.echo is None:
            return
        line = self._timer_text(remain)
        lines = self._echo_lines()
        if self.timer_box is not None and self.timer_box is not self.echo:
            self.echo.replace_last(lines)
            if not self._timer_anchored:
                # 提示框若已写满，先清掉，否则动态行会被 keep_overflow 丢弃、
                # 导致倒计时看不见。
                if len(self.timer_box.raw_text) >= self.timer_box.max_visible_lines:
                    self.timer_box.clear_text(0)
                # 动态块起点定到当前末尾：只接管倒计时这一行，
                # 框里已有的战斗日志完全不动。
                self.timer_box.truncate_to(0)
                self._timer_anchored = True
            self.timer_box.replace_last([line])
        else:
            lines.append(line)
            self.echo.replace_last(lines)
        # 探针：记录每次实际写入的倒计时行，供自检/调试观察（正常运行无副作用）
        self.timer_probe.append(line)

    def run(self):
        echo = self.echo
        # 建立确定性基线：
        #   1. 记下输入前已有的提示行（例如"请输入你的攻击！"）
        #   2. 把它们从文本框里摘掉，之后由输入循环自己负责重绘
        # 这样"提示 + 输入回显 + 倒计时"三块内容完全由本函数管理，
        # replace_last 要回退的行数恒等于上一次写入的行数，不会误删历史文本。
        if echo is not None:
            cap = self.prompt_capture
            self.prompt_lines = list(echo.raw_text[-cap:]) if cap else []
            self.prompt_colors = list(echo.raw_text_colors[-cap:]) if cap else []
            self.prompt_prefix = line_color_prefix(self.prompt_lines[-1]) if self.prompt_lines else ""
            echo.truncate_to(len(self.prompt_lines))
            echo._dynamic_lines = list(self.prompt_lines)
            self._mark_echo()

        started_ms = game.pump.now_ms() if self.time_limit_s else None
        hard_deadline = None
        if self.time_limit_s:
            # 死限 = 反应宽限 + 限时。即使玩家一个字都不打，也一定会返回。
            hard_deadline = started_ms + int((REACTION_GRACE_S + self.time_limit_s) * 1000)
        # 倒计时起点 = 提示（限时攻击的黄色文本）出现的那一刻，而不是"检测到玩家输入"之后。
        # 这样玩家一看到提示就开始计时，不会因为"还没按键"而白拿时间。
        tick_started = started_ms
        last_timer_draw = -10 ** 9
        submitted = False
        result = ""
        timer_visible = False

        while True:
            dt = game.pump.frame()          # 每帧都刷新：倒计时可见、状态栏实时
            now = game.pump.now_ms()
            el = game.pump.inject_script()

            # ---------- 超时判定（提交优先于超时） ----------
            if hard_deadline is not None and now >= hard_deadline:
                self._mark_echo()
                result = self.input_str
                break
            if tick_started is not None:
                remain = self.time_limit_s - (now - tick_started) / 1000.0
                if remain <= 0:
                    self._mark_echo()
                    result = self.input_str
                    break
                if now - last_timer_draw >= TIMER_REFRESH_MS or el is not None:
                    last_timer_draw = now
                    self._show_wait(remain)
                    timer_visible = True

            # ---------- 事件：优先处理脚本注入（自检用） ----------
            if el is not None:
                if el.type == pygame.KEYDOWN:
                    key, uni = el.key, (getattr(el, "unicode", "") or "")
                else:
                    key, uni = None, ""
            else:
                # 只接受 KEYDOWN：鼠标点击等事件不能在这里被当作按键读取。
                # 限时输入必须给出等待上限，否则玩家不按键时永远回不到超时判定。
                if hard_deadline is not None:
                    wait_ms = max(10, min(60, int(hard_deadline - now)))
                else:
                    wait_ms = None
                ev = next_event(lambda e: e.type == pygame.KEYDOWN, bound_ms=wait_ms)
                if ev is None:                              # 等待上限到点：回去检查超时
                    continue
                key, uni = ev.key, (getattr(ev, "unicode", "") or "")


            mapped = KEY_MAP.get(key) if key is not None else None
            if mapped is None and uni.upper() in self.valid_chars and uni:
                mapped = uni.upper()
            if mapped is None:
                continue

            if mapped == "\x1b":             # ESC 主动放弃提交，返回已输入内容
                self._mark_echo()
                result = self.input_str
                break

            if mapped == "\r":
                if self.allow_short:
                    ok = len(self.input_str) > 0
                else:
                    ok = len(self.input_str) == self.n
                if ok:
                    self._mark_echo()
                    result = self.input_str
                    submitted = True
                    break
                # 提交失败：提示但不破坏已输入内容（旧版会清空重来）
                game.text_reader.box2.add_text("格式错误，请重新输入！")
                self._mark_echo()
                continue

            if mapped == "\b":
                if self.input_str:
                    self.input_str = self.input_str[:-1]
                    self._mark_echo()
                continue

            if mapped in self.valid_chars and len(self.input_str) < self.n:
                self.input_str += mapped
                self._mark_echo()
                if self.time_limit_s:
                    remain = self.time_limit_s - (now - tick_started) / 1000.0
                    self._show_wait(remain)
                    timer_visible = True
                    last_timer_draw = now

        if echo is not None:
            # 提交成功：保留提交内容（颜色按 echo_color，普通输入为白色），随后剧情继续
            # 超时/放弃：同样保留已输入内容并补一空行，避免后续 add_text 覆盖玩家所见
            result_line = self.echo_color + self.input_str if self.input_str else ""
            if submitted:
                if self.keep_prompt_on_submit:
                    echo.replace_last(self.prompt_lines + [result_line])
                else:
                    echo.replace_last([result_line] if result_line else [""])
            else:
                echo.replace_last(self.prompt_lines + [self.prompt_prefix + self.input_str, ""])
            # 本次输入结束，动态块作废并把标记推到末尾，
            # 避免下一次输入把这些行误判成"自己该替换的行"。
            echo._dynamic_lines = []
            echo._marker_idx = len(echo.raw_text)
        # 输入结束：撤掉提示框里的倒计时行，避免"剩余时间 0.0 秒"残留。
        if self._timer_anchored and self.timer_box is not None:
            try:
                self.timer_box.drop_dynamic()
            except Exception:                       # noqa: BLE001
                pass
            self._timer_anchored = False
        return result


def get_input_line(n, text_reader, t=None, valid_chars={'A', 'B', 'C', 'D'}, allow_short=False,
                   echo_color=None):
    """
    与原版同名同参，内部改为非阻塞实现。
      n            需要的字符数
      text_reader  提供 box1 作为输入回显区
      t            限时秒数（支持小数）；None 表示不限时
      valid_chars  允许输入的字符集合
      allow_short  True 时只要非空即可提交
    返回：提交 / 超时时的已输入字符串（超时可能短于 n，交战斗逻辑判定）
    """
    # prompt_capture=1：只把末尾那一行（如"请输入你的攻击！"）当作本次输入的提示，
    # 前面的剧情/战斗日志保持原样，不会被输入回显反复重绘或误删。
    # echo_color 默认 None（白色）：普通选项与常规战斗的输入与原版一致为白色；
    # 只有限时攻击才传 "/y"，让"黄色=限时"这一视觉约定保持不变。
    # 限时输入：倒计时统一显示到下方提示文本框（box2）；
    # 不限时的普通输入保持原样（只回显在主文本框里）。
    timer_box = getattr(text_reader, "box2", None) if t else None
    return TextInput(n, valid_chars, allow_short, t, prompt=None,
                     echo=text_reader.box1, prompt_capture=1,
                     echo_color=echo_color, timer_box=timer_box).run()


# ============================================================================
# 6. 道具 / 背包 / 玩家
# ============================================================================

class Item:
    def __init__(self, item_id):
        item_id = int(item_id)
        self.name = item_data[item_id]["name"]
        self.description = item_data[item_id]["description"]
        self.id = item_id
        self.type = self._judge_item_type(item_data)

        self.battle_usable = item_data[item_id].get("battle", False)
        self.use_effects = item_data[item_id].get("use", [])
        self.stackable = item_data[item_id].get("stackable", False)

        self.attack_bonus = item_data[item_id].get("attack", 0)
        self.normal_res = item_data[item_id].get("resistance", 1.0)
        self.defense_res = item_data[item_id].get("defense_resistance", 1.0)
        self.equip_type = self._judge_equip_subtype()

        self.unthrowable = not item_data[item_id].get("throwable", True)

    def _judge_item_type(self, item_data):
        if "use" in item_data[self.id]:
            return "food"
        elif "attack" in item_data[self.id] or "resistance" in item_data[self.id]:
            return "equip"
        else:
            return "other"

    def _judge_equip_subtype(self):
        if self.type != "equip":
            return None
        return "weapon" if self.attack_bonus > 0 else "armor"

    def use(self, player, enemy=None):
        if self.type == "food":
            return self._use_consumable(player, enemy)
        elif self.type == "equip":
            return self._use_equipment(player)
        else:
            return f"【提示】{self.name}（{self.type}）无法使用，仅作为剧情道具"

    def _use_item(self, _id, battle="0"):
        """
        使用一件道具。

        支持的字段：
            health+N / health-N   回血 / 扣血
            attack+N              本场攻击力提升
            harm N                对敌人造成 N 点固定伤害
            enemyres+N            本回合敌方双抗性 +N（玩家伤害更高）
        """
        # 注意：有些道具（魔法瓶 / COSH血包 / 冰盾）根本没有 "use" 键，
        # 用 [] 取值会 KeyError，必须 .get()。
        funct = sec_data["items"][_id].get("use")
        if not funct:
            # 带 battle 标记却没有 use 字段：安全跳过，避免 len(None) 崩溃
            game.text_reader.box2.add_text("这个道具暂时没有效果。")
            game.update()
            return
        for i in range(len(funct)):
            effect = funct[i]
            if not isinstance(effect, str):
                continue
            if "health" in effect:
                amount = int(extract_end_num(effect))
                if amount >= 0:
                    player.add_hp(amount)
                    game.text_reader.box2.add_text(f"你恢复了{amount}点血量！")
                else:
                    # 扣血：原来这里是静默的，玩家不知道自己掉了血
                    player.sub_hp_1(-amount)
                    game.text_reader.box2.add_text(f"你受到了{-amount}点伤害！")
            if "attack" in effect:
                battle.current_att += int(extract_end_num(effect))
            if effect.startswith("enemyres"):
                # 本回合提高敌人的两种抗性 -> 玩家打它更疼（只持续一回合）
                amount = extract_end_float(effect)
                if amount and hasattr(battle, "enemy_res_turn_buff"):
                    battle.enemy_norm_res += amount
                    battle.enemy_def_res += amount
                    battle.enemy_res_turn_buff += amount
                    game.text_reader.box2.add_text(
                        "敌方的抗性被搅乱了！本回合它受到的伤害会更高！")
            if effect.startswith("harm"):
                # 对敌人造成固定伤害。用 startswith 而不是 "harm in effect"，
                # 否则 "defer 1 harm 20"（电子爆球的延迟伤害）会被误当成立即伤害。
                dmg = int(extract_end_num(effect))
                if hasattr(battle, "enemy_hp"):
                    battle.enemy_hp -= dmg
                    game.text_reader.box2.add_text(
                        f"你对{battle.name}造成了{dmg}点伤害！")
        # 道具效果提示写完后立即刷新一次，确保玩家马上看到
        # （与 main_fight 里 add_text + game.update() 的节奏保持一致）
        game.update()

    def _use_consumable(self, player, enemy=None):
        return self._use_equipment(player)

    def _use_equipment(self, player):
        return f"装备了{self.name}，效果待实现"


class Bag:
    def __init__(self):
        self.volume = trd_data["maxItems"]
        self.items = list(data["bag"])

    def check_item(self):
        return len(self.items) < self.volume

    def add_item(self, item_id):
        if self.check_item():
            self.items.append(item_id)

    def remove_item(self, pos):
        pos = int(pos)
        if 0 <= pos < len(self.items):
            self.items.pop(pos)


class Player:
    def __init__(self):
        self.bag = bag                     # 与全局 bag 指向同一对象
        self.att = data["att"]
        self.norm_res = data["res"]
        self.def_res = data["def_res"]
        self.dodge_rate = data["dodge_rate"]
        self.money = data["money"]
        self.chapter = data["chapter"]
        self.fun = random.randint(1, 100) if data["fun"] == -1 else data["fun"]
        # 顺序修正：先设 max_hp，再设 hp，否则 hp 的钳位会读到不存在的属性
        self.max_hp = trd_data["maxHealth"]
        self._lock_hp_at_1 = False
        self.hp = data["hp"]
        self.weapon = data["weapon"]
        self.armor = data["armor"]

    def weapon_equip(self, _id):
        self.att = 10 + sec_data["items"][_id]["attack"]
        self.weapon = _id
        # 原版写 bag.items.remove(_id)，依赖全局同名变量；这里显式用 self.bag
        if _id in self.bag.items:
            self.bag.items.remove(_id)

    def armor_equip(self, _id):
        self.norm_res = sec_data["items"][_id]["resistance"]
        self.def_res = sec_data["items"][_id]["defense_resistance"]
        self.armor = _id
        if _id in self.bag.items:
            self.bag.items.remove(_id)

    @property
    def hp(self):
        return self._hp

    @hp.setter
    def hp(self, value):
        if value > self.max_hp:
            self._hp = self.max_hp
        else:
            if self._lock_hp_at_1:
                self._hp = max(1, value)
            else:
                if value < 0:
                    self._hp = 0
                    self.trigger_death_screen()
                else:
                    self._hp = value

    def set_lock_mode(self, enable):
        self._lock_hp_at_1 = enable

    def add_hp(self, amount):
        self.hp += amount
        game.view_status()

    def sub_hp_0(self, amount):
        # 不锁血
        if amount <= 0:
            return
        current_lock_mode = self._lock_hp_at_1
        self._lock_hp_at_1 = False
        self.hp -= amount
        self._lock_hp_at_1 = current_lock_mode
        game.view_status()

    def sub_hp_1(self, amount):
        # 锁一血
        if amount <= 0:
            return
        current_lock_mode = self._lock_hp_at_1
        self._lock_hp_at_1 = True
        self.hp -= amount
        self._lock_hp_at_1 = current_lock_mode
        game.view_status()

    def snapshot(self):
        """记录玩家可变的全部状态（用于 DLC 前后还原，不影响主游戏）。"""
        return {
            "hp": self.hp,
            "att": self.att,
            "norm_res": self.norm_res,
            "def_res": self.def_res,
            "dodge_rate": self.dodge_rate,
            "money": self.money,
            "chapter": self.chapter,
            "fun": self.fun,
            "max_hp": self.max_hp,
            "weapon": self.weapon,
            "armor": self.armor,
            "bag_items": list(self.bag.items),
            "bag_volume": self.bag.volume,
            "_lock_hp_at_1": self._lock_hp_at_1,
        }

    def restore(self, snap):
        """按快照还原（键顺序保证 hp 钳位读到正确的 max_hp）。"""
        self.max_hp = snap["max_hp"]
        self._lock_hp_at_1 = snap["_lock_hp_at_1"]
        self.hp = snap["hp"]
        self.att = snap["att"]
        self.norm_res = snap["norm_res"]
        self.def_res = snap["def_res"]
        self.dodge_rate = snap["dodge_rate"]
        self.money = snap["money"]
        self.chapter = snap["chapter"]
        self.fun = snap["fun"]
        self.weapon = snap["weapon"]
        self.armor = snap["armor"]
        self.bag.items = list(snap["bag_items"])
        self.bag.volume = snap["bag_volume"]

    def trigger_death_screen(self):
        """
        玩家 HP 归零。
        抛出 PlayerDied，由 Battle.fight() 捕获并结束战斗；
        调用方（DLC 入口）据此把玩家送回主菜单，方便重复挑战。
        """
        game.text_reader.box1.add_text("你倒下了……")
        game.update()
        raise PlayerDied()


# ============================================================================
# 7. 战斗
# ============================================================================

class Battle:
    def __init__(self, _id):
        self.id = _id
        self.name = sec_data["enemy"][sec_data["battle"][self.id]["enemy"]]["name"]
        self.tutorial = get_dict(sec_data["battle"][_id], "tutorial", False)
        self.withXk = get_dict(sec_data["battle"][_id], "withXk", False)
        self.octahedron = get_dict(sec_data["battle"][_id], "octahedron", False)
        self.money = get_dict(sec_data["battle"][_id], "win", ["cm + [0,0]"])
        self.enemy_hp = get_dict(sec_data["enemy"][sec_data["battle"][_id]["enemy"]], "health", 0)
        self.enemy_att = get_dict(sec_data["enemy"][sec_data["battle"][_id]["enemy"]], "attack", 0)
        self.enemy_norm_res = get_dict(sec_data["enemy"][sec_data["battle"][_id]["enemy"]], "resistance", 0)
        self.enemy_def_res = get_dict(sec_data["enemy"][sec_data["battle"][_id]["enemy"]], "defense_resistance", 0)
        self.enemy_res_rate = get_dict(sec_data["enemy"][sec_data["battle"][_id]["enemy"]], "defendRate", 0)
        self.enemy_message = get_dict(sec_data["enemy"][sec_data["battle"][_id]["enemy"]], "message", [])
        self._tp = 0
        self.current_enemy_att = self.enemy_att
        self.current_att = player.att
        self.extra_res = 0
        self.extra_enemy_res = 0
        # "敌方抗性提升"类道具（如 CRD硬糖）的当回合增量，回合开始时会回退
        self.enemy_res_turn_buff = 0.0
        self.round = 0
        self.victory = False
        self.heal_magic_point = data["health_magic"]
        self.attack_magic_point = data["attack_magic"]
        self.black_magic_point = data["black_magic"]
        self.defense_mode = False
        self.enemy_defense_mode = False
        self.octahedron_incoming = False     # 星空是否已亮出几何八面体（预警）
        self.player_died = False             # 本场战斗是否以玩家阵亡告终
        # 本场是否使用过几何八面体（战斗胜利时据此打点，见 win()）
        self.used_octahedron = False
        if self.id == "0":
            self.CRD_talk = False
        if self.id == "6":
            self.long_attackA = False
        if self.id == "13":
            self.horse_round = 1
            self.ex_attack = 1
            self.multi_attack = 0
            self.weapon_hp = 5
            # 机械木马战：我方全程"所有抗性 -0.2"的 buff（打赢木马的战术前提）。
            # 用 extra_res 实现而不是改 player.norm_res/def_res，
            # 这样战斗结束不会污染玩家属性、也不影响其它战斗。
            self.extra_res += 0.2
        self.act_list = [{"name": "治疗魔法", "consume": self.heal_magic_point},
                         {"name": "战斗魔法", "consume": self.attack_magic_point},
                         {"name": "黑暗魔法", "consume": self.black_magic_point}]
        if self.octahedron:
            self.oct_point = 0
            self.act_list.append({"name": "几何八面体", "consume": self.oct_point})
        if self.id in {"D1", "D2"}:
            self.act_list.append({"name": "汲取魔法", "consume": 30})
            self.xk_magic = 0
        else:
            self.xk_magic = None

    @property
    def tp(self):
        return self._tp

    @tp.setter
    def tp(self, value):
        if value < 0:
            self._tp = 0
        elif value > 100:
            self._tp = 100
        else:
            self._tp = value

    def add_tp(self, amount):
        self.tp += amount

    def sub_tp(self, amount):
        self.tp -= amount

    def click_text(self, text):
        game.text_reader.box1.add_text(text)
        game.update()
        wait_for_click()

    def start(self):
        game.text_reader.box1.clear_text(0)
        game.update()
        if sec_data["enemy"][sec_data["battle"][self.id]["enemy"]]["name"] != "8":
            game.text_reader.box1.add_text(f"战斗开始，对战{self.name}")
        sleep(0.6)

    def present_round(self):
        self.round += 1
        game.text_reader.box1.clear_text(0)
        game.text_reader.box1.add_text(f"第{self.round}回合")
        game.update()
        sleep(0.6)
        if self.octahedron:
            self.oct_point = int(self.tp)
        if self.id in {"0", "7"} and self.enemy_hp <= 100 and self.enemy_att < 20:
            self.enemy_att += 5
            self.click_text("CRD握紧了他的长矛，CRD的攻击力增加了！")
        if self.id == "8" and self.round == 3:
            self.enemy_att += 10
            self.click_text("CRD：什么？你怎么还没有把他们收拾掉？！快使用战斗魔法吧！")
            self.click_text("短矛使用了战斗魔法！短矛的攻击力大幅提升了！")
            self.click_text("星空：...Zero，为什么战斗魔法在我们手里就这么弱呢？")
        if self.id == "6" and self.enemy_hp <= 120 and self.long_attackA == False:
            self.click_text("四面体缩小了自己的二面角，接下来每次攻击你需要输入7个字母！")
            self.long_attackA = True
        self.defense_mode = False
        self.current_enemy_att = self.enemy_att
        # 回退上回合由道具造成的"敌方抗性提升"（该效果只持续一回合）
        if self.enemy_res_turn_buff:
            # round 到 6 位：避免 0.9 - 0.2 之类算出 0.9000000000000001，
            # 多次使用后误差会累积。
            self.enemy_norm_res = round(
                self.enemy_norm_res - self.enemy_res_turn_buff, 6)
            self.enemy_def_res = round(
                self.enemy_def_res - self.enemy_res_turn_buff, 6)
            self.enemy_res_turn_buff = 0.0
        if self.id == "12" and random.randint(1, 2) == 1:
            if random.randint(1, 2) == 1:
                self.click_text("一个骷髅拿起了盾,你的攻击下降了！")
                self.current_att -= 5
            else:
                self.click_text("一个骷髅拿起了三叉戟,对方的攻击提升了！")
                self.current_enemy_att += 5
        if self.id in {"10", "11"} and random.randint(1, 2) == 1:
            self.click_text("鹿法师使用了火魔法！鹿法师的ATT暂时提高了10点！")
            self.current_enemy_att += 10
        if self.id in {"15", "16"} and self.round % 3 == 0:
            # 每 3 回合强化剑阵：攻击力永久 +6，拖得越久越疼
            self.enemy_att += 6
            self.current_enemy_att = self.enemy_att
            self.click_text("扑克守卫加强了剑阵的魔法指数！")
        if self.id == "13":
            self.multi_attack = 0
            if self.enemy_hp <= 350:
                self.click_text("机械木马的外壳受损了！")
                self.click_text("机械木马使用了【自我修复】！机械木马的HP回升了100点！")
                self.enemy_hp += 100
                if self.horse_round == 1:
                    self.click_text("“呃……这样真的能击败它吗？”水晶说道。")
                    self.click_text("“Zero就不能用点什么手段吗……”一个骷髅抱怨道。")
                    self.click_text("“呃……对了！我看到这个木马的炮管，在平常的时候好像都是掩着的，"
                                    "说不定这就是它的弱点！Zero，它等下发动炮弹攻击的时候，你向炮管打去，"
                                    "看看会怎么样！”水晶说。")
                    self.click_text("【胜利条件】在重火力回合累计对机械木马造成五次克制")
                self.horse_round = 2
            self.ex_attack = (self.ex_attack + 1) % 5
            if self.ex_attack == 0:
                self.click_text("机械木马正在准备一发重型火力攻击！")
            if self.ex_attack != 0:
                if random.randint(1, 7) == 2 and self.round != 1:
                    self.click_text("机械木马正在准备一发散弹攻击！")
                    self.multi_attack = 1
        self.current_att = player.att
        game.text_reader.box2.clear_text(0)

    def prepare(self):
        if self.tutorial and self.round == 1:
            self.click_text("星空说：让我描述详细一点吧，在魔法系统下，战斗就是我们的【魔法核心】相互接触的过程，"
                            "每个人都有一个【魔法核心】，只不过大多数人都不会用罢了，我来教你怎么使用。")
            self.click_text("星空跟你详细说明了使用魔法核心的方法，你试了一下，突然你感觉世界一下就改变了！")
            self.click_text("星空：现在我们进入了战斗界面！当你听完我的这些话后，就可以加入战斗了。"
                            "战斗分为准备阶段和对战阶段，在准备阶段时，你可以尝试A【物品】、B【防御】、C【魔法】、D【跳过】。"
                            "物品指的是消耗品或带冷却的道具；跳过是指直接进入攻击环节。不过你现在没有魔法值，没有物品，选择【防御】吧。"
                            "虽然我们无法造成伤害，也没有防具，但防御可以增加魔法值！")
        if self.id == "0" and player.hp <= 80:
            if not self.CRD_talk:
                self.click_text("CRD：哈！你这个对战斗一窍不通的小可爱！你怎么不去观察观察敌人的攻击偏好？")
                self.click_text("CRD：如果你用你的小眼睛多看看我的攻击...你就不会被打的这么惨啦！")
                self.click_text("星空：不同的敌人在攻击的字母上会有不同的偏好，熟悉这一点，或许就可以反败为胜")
                self.CRD_talk = True
        game.text_reader.box1.add_text(f"您当前hp为{player.hp}，魔法值为{self.tp}")
        game.text_reader.box1.add_text(f"{self.name}的hp为{self.enemy_hp}，攻击力为{self.current_enemy_att}")
        if self.id == "13":
            if self.horse_round == 2:
                game.text_reader.box1.add_text(f"机械木马的炮管耐久度为{self.weapon_hp}")
        if self.id in {"D1", "D2"}:
            game.text_reader.box1.add_text(f"星空的魔法值为{self.xk_magic}点")
        game.update()
        end = True
        while end:
            game.text_reader.box1.add_text("请选择您的行动")
            game.text_reader.box1.add_text("A.物品 B.防御 C.魔法 D.跳过")
            game.update()
            choose = get_input_line(n=1, text_reader=game.text_reader, t=None,
                                    valid_chars={"A", "B", "C", "D"}, allow_short=False)
            if choose == "A":
                fight_item = []
                for i in range(len(bag.items)):
                    if sec_data["items"][bag.items[i]].get("battle", False):
                        fight_item.append(bag.items[i])
                s = ""
                for i in range(len(fight_item)):
                    s += str(i + 1) + "." + sec_data["items"][fight_item[i]]["name"] + " "
                game.text_reader.box1.add_text(s)
                game.update()
                choose = get_input_line(1, game.text_reader, None,
                                        {"0", "1", "2", "3", "4", "5", "6", "7", "8", "9"}, True)
                if choose == "":
                    # 超时/放弃：回到行动选择，避免 int("") 崩溃
                    continue
                choose = int(choose)
                if 1 <= choose <= len(fight_item):
                    selected_item = fight_item[choose - 1]
                    item = Item(selected_item)
                    # 必须把自己（当前 Battle）传进去：_use_item 里
                    # "attack+N" 类效果要写 battle.current_att。
                    # 原实现漏传，battle 取到默认值字符串 "0"，于是
                    # 一旦使用带 attack 加成的战斗道具就 AttributeError。
                    item._use_item(selected_item, self)
                    bag.remove_item(bag.items.index(selected_item))
                    end = False
                else:
                    game.text_reader.box1.add_text("找不到对应的物品呢")
                wait_for_click()
            if choose == "B":
                self.defense_mode = True
                self.tp += 30
                self.click_text("你选择了防御！你受到的伤害降低了")
                end = False
                if self.tutorial and self.round == 1:
                    game.text_reader.box1.add_text("星空：很好！防御可以减免你所受到的伤害，同时回复一定魔法值，"
                                                   "但防御也意味着你无法对敌人造成伤害，请视情况使用")
                    wait_for_click()
            if choose == "C":
                if self.tutorial and self.round == 1:
                    game.text_reader.box1.add_text("星空：你……不选防御吗？或许你有你独特的见解吧")
                    wait_for_click()
                choose_list = set()
                s = ""
                for i in range(len(self.act_list)):
                    s += chr(65 + i) + "."
                    choose_list.add(chr(65 + i))
                    s += self.act_list[i]["name"] + "("
                    if self.act_list[i]["name"] == "黑暗魔法":
                        s += "???)"
                    elif self.act_list[i]["name"] == "几何八面体":
                        s += str(self.tp) + "魔法值) "
                    else:
                        s += str(self.act_list[i]["consume"]) + "魔法值) "
                game.text_reader.box1.add_text(s)
                game.update()
                choose = get_input_line(1, game.text_reader, None, choose_list)
                if choose == "":
                    continue
                choose = ord(choose) - 65
                if choose >= len(self.act_list):
                    continue
                if self.act_list[choose]["name"] == "治疗魔法":
                    if self.tp >= self.act_list[choose]["consume"]:
                        self.sub_tp(self.act_list[choose]["consume"])
                        player.add_hp(data["magic_health"])
                        end = False
                        self.click_text(f"你使用了治疗魔法！你的hp增加了{data['magic_health']}点！")
                    else:
                        self.click_text("你的魔法值不足以使用此魔法！")
                elif self.act_list[choose]["name"] == "战斗魔法":
                    if self.tp >= self.act_list[choose]["consume"]:
                        self.sub_tp(self.act_list[choose]["consume"])
                        self.current_att += data["magic_attack"]
                        end = False
                        self.click_text(f"你使用了战斗魔法！你的att增加了{data['magic_attack']}点！")
                    else:
                        game.text_reader.box1.add_text("你的魔法值不足以使用此魔法！")
                elif self.act_list[choose]["name"] == "黑暗魔法":
                    self.click_text("*******")
                elif self.act_list[choose]["name"] == "几何八面体":
                    self.used_octahedron = True      # 打点依据（见 win()）
                    ex_hurt = int(self.tp / 2)
                    self.enemy_hp -= ex_hurt
                    self.click_text(f"你使用了几何八面体！你对{self.name}造成了{ex_hurt}点伤害！")
                    end = False
                    self.sub_tp(self.tp)
                elif self.act_list[choose]["name"] == "汲取魔法":
                    if self.tp >= self.act_list[choose]["consume"]:
                        self.sub_tp(self.act_list[choose]["consume"])
                        end = False
                        self.click_text("你使用了汲取魔法！星空的魔法值被吸收了！")
                        self.xk_magic -= random.randint(15, 50)
                        if self.id == "D1":
                            player.add_hp(random.randint(5, 20))
                        else:
                            player.add_hp(random.randint(10, 30))
                        if self.xk_magic < 0:
                            self.xk_magic = 0
                    else:
                        self.click_text("你的魔法值不足以使用此魔法！")
                wait_for_click()
            if choose == "D":
                end = False
                if self.tutorial and self.round == 1:
                    game.text_reader.box1.add_text("星空：你……不选防御吗？或许你有你独特的见解吧")
                    game.update()
                    wait_for_click()

    def main_fight(self):
        enemy_fight = generate_weighted_string({"A": 1, "B": 1, "C": 1, "D": 1}, 5)
        if self.id == "0" or self.id == "7":
            enemy_fight = generate_weighted_string({"A": 1.2, "B": 1, "C": 1.2, "D": 1.8}, 5)
        if self.id == "6":
            if self.long_attackA:
                enemy_fight = generate_weighted_string({"A": 1, "B": 1, "C": 1, "D": 1}, 7)
        if self.tutorial and self.round == 1:
            game.text_reader.box1.add_text("星空：总之，现在是进入【战斗】的时间了！")
            wait_for_click()
            game.text_reader.box1.add_text("敌人会利用A、B、C、D四种方式攻击你，每回合攻击五次，"
                                           "其中，D克A克B克C克D，每多一次克制被克制方就会受到克制方的一次伤害。"
                                           "这个木马接下来会使用AABBB攻击，回复DDAAA来阻止它吧！")
            enemy_fight = "AABBB"
        if self.id == "4" and random.randint(1, 3) == 1:
            # 原版写成 random.choice("AAAAA","BBBBB",...) —— 多参数会直接 TypeError
            enemy_fight = random.choice(["AAAAA", "BBBBB", "CCCCC", "DDDDD"])
        game.text_reader.box1.add_text(random.choice(self.enemy_message))
        game.update()
        wait_for_click()
        game.text_reader.box1.add_text("请输入你的攻击！")
        game.update()
        if self.id == "6":
            if self.long_attackA:
                player_fight = get_input_line(7, game.text_reader, None, {"A", "B", "C", "D"})
            else:
                player_fight = get_input_line(5, game.text_reader, None, {"A", "B", "C", "D"})
        else:
            player_fight = get_input_line(5, game.text_reader, None, {"A", "B", "C", "D"})
        # 用抗性的好处在于不用做伤害小于0的判断
        hurt_count = 0          # 我方对敌伤害
        enemy_hurt_count = 0    # 敌方对我伤害
        hurt_list = ["AB", "BC", "CD", "DA"]
        enemy_hurt_list = ["BA", "CB", "DC", "AD"]
        game.text_reader.box1.add_text(f"敌方的攻击是{enemy_fight}")
        game.update()
        wait_for_click()
        for i in range(min(len(enemy_fight), len(player_fight))):
            s = player_fight[i] + enemy_fight[i]
            if s in hurt_list:
                hurt_count += self.current_att
                if self.id == "13":
                    if self.ex_attack == 0 and self.horse_round == 2:
                        # 重火力回合的每次克制扣 1 点【炮管耐久】（通关条件）。
                        # 原实现写的是 self.hp（Battle 没有这个属性），
                        # 一旦在重火力回合打出克制就会 AttributeError 崩溃。
                        self.weapon_hp -= 1
            if s in enemy_hurt_list:
                enemy_hurt_count += self.current_enemy_att
        if self.defense_mode:
            enemy_hurt_count = int((player.def_res - self.extra_res) * enemy_hurt_count)
        else:
            enemy_hurt_count = int((player.norm_res - self.extra_res) * enemy_hurt_count)
        if self.enemy_defense_mode:
            hurt_count = int((self.enemy_def_res - self.extra_enemy_res) * hurt_count)
        else:
            hurt_count = int((self.enemy_norm_res - self.extra_enemy_res) * hurt_count)
        if self.defense_mode:
            game.text_reader.box2.add_text("你选择了防御，此次攻击不计算伤害")
            game.update()
            wait_for_click()
        else:
            game.text_reader.box2.add_text(f"你对{self.name}造成了{hurt_count}点伤害！")
            self.enemy_hp -= hurt_count
            if self.id == "13":
                if self.ex_attack == 0 and self.horse_round == 2:
                    game.text_reader.box2.add_text(f"你对机械木马的炮管造成了{int(hurt_count // self.current_att)}点伤害！")
            game.update()
            wait_for_click()
        if self.withXk:
            if self.enemy_defense_mode:
                xk_hurt_count = int(15 * self.enemy_def_res)
            else:
                xk_hurt_count = int(15 * self.enemy_norm_res)
            game.text_reader.box2.add_text(f"星空对{self.name}造成了{xk_hurt_count}点伤害！")
            self.enemy_hp -= xk_hurt_count
            game.update()
            wait_for_click()
        game.text_reader.box2.add_text(f"{self.name}对你造成了{enemy_hurt_count}点伤害！")
        if self.id in {"0"}:
            player.sub_hp_1(enemy_hurt_count)
        else:
            player.sub_hp_0(enemy_hurt_count)
        game.update()
        wait_for_click()

    def limit_fight(self, t_limit, clear_first=False):
        """
        限时输入。原版这里用阻塞式 get_input_line，时间从进入函数起算，
        且等待期间画面完全冻结 —— 现在改为从第一次有效按键起算 + 实时倒计时。

        clear_first：是否在写入"敌方的攻击是XXX"之前清空主文本框。
            敌人连续多段攻击时，只在第一段传 True（避免重复清空把上一段
            的攻击信息也抹掉），从而保证这一段攻击一定能显示出来。
        """
        if self.tutorial:
            self.click_text("星空：除了正常的攻击以外，一些敌人还会使用限时攻击！")
            self.click_text("星空：当敌人使用限时攻击时，对方会首先展示自己的字母攻击！"
                            "而你需要在限定的时间内回复克制对方的字母，如果出错或者超时，就会受到伤害！")
            self.click_text("星空：我已经为木马设定了一次限时攻击！因为是测试，我就把时间设置在10秒吧，"
                            "哈哈，限时攻击的字母会被标识为黄色，快来试试做出防御吧！")
        if self.id == "7":
            enemy_fight = generate_weighted_string({"A": 1, "B": 1, "C": 1, "D": 1}, 7)
            num = 7
        elif self.id == "8":
            enemy_fight = generate_weighted_string({"A": 1, "B": 1, "C": 1, "D": 1}, 3)
            num = 3
        else:
            enemy_fight = generate_weighted_string({"A": 1, "B": 1, "C": 1, "D": 1}, 5)
            num = 5
        if clear_first:
            # 清空主文本框：避免多回合累积的文字触发"换页/清屏"，
            # 把刚写入的敌方攻击挤掉或盖掉。
            game.text_reader.box1.clear_text(0)
        game.text_reader.box1.add_text(f"/y敌方的攻击是{enemy_fight}")
        game.text_reader.box1.add_text("请输入你的攻击！")
        game.update()
        enemy_hurt_count = 0
        # 限时攻击：输入回显黄色，与原版"限时攻击的字母会被标识为黄色"一致
        player_fight = get_input_line(num, game.text_reader, t_limit, {"A", "B", "C", "D"}, True,
                                      echo_color="/y")
        hurt_list = ["AB", "BC", "CD", "DA"]
        perfect = True
        for i in range(len(enemy_fight)):
            if i < len(player_fight):
                s = player_fight[i] + enemy_fight[i]
                if s not in hurt_list:
                    enemy_hurt_count += self.current_enemy_att
                    perfect = False
            else:
                enemy_hurt_count += self.current_enemy_att
                perfect = False
        if perfect:
            if self.id not in {"8"}:
                extra_hurt = int(random.randint(9, 25) / 10 * (self.current_att))
                game.text_reader.box1.add_text(f"你完美的挡住了敌方的攻击！你对敌方反击造成了{extra_hurt}点伤害！")
            elif self.id == "8":
                extra_hurt = 5
            self.enemy_hp -= extra_hurt
            game.update()
            wait_for_click()
        else:
            game.text_reader.box2.add_text(f"你受到了{enemy_hurt_count}点伤害！")
            if self.id in {"0"}:
                player.sub_hp_1(enemy_hurt_count)
            else:
                player.sub_hp_0(enemy_hurt_count)
            game.update()
            sleep(0.5)

    def win(self):
        if self.enemy_hp <= 0 and self.id not in {"13"}:
            game.text_reader.box1.add_text("你胜利了！")
            game.update()
            wait_for_click()
            self.money = self._payout()
            game.text_reader.box1.add_text(f"你获得了{self.money}CM币！")
            player.money += self.money
            game.update()
            wait_for_click()
            if self.id == "0":
                self.click_text("CRD喊道：“什么？你们战胜了我？那我只好……加入你们了。”")
                self.click_text("星空：“什么？！”")
                self.click_text("“骗你们的！嘿嘿，咱们下次再会！”CRD说着突然凭空消失了。")
            if self.id in {"D1", "D2"}:
                # 原版这里调用 json.simulate_load(f) —— json 模块没有这个函数，
                # DLC 战斗结束必然 AttributeError。改为统一的存档复位流程。
                self._reset_after_dlc()
            # 跨剧情打点：二战 CRD（battle 7）胜利且用过几何八面体 -> v200
            if self.id == "7" and self.used_octahedron:
                if add_record("v200"):
                    save_records()
                    game.text_reader.box2.add_text("（记录：v200）")
            self.victory = True
        elif self.id == "13":
            if self.weapon_hp <= 0:
                self.click_text("你摧毁了机械木马的炮管！")
                self.click_text("机械木马发出剧烈抖动后停机在了地上，你胜利了！")
                self.money = self._payout()
                game.text_reader.box1.add_text(f"你获得了{self.money}CM币！")
                player.money += self.money
                game.update()
                wait_for_click()
                self.victory = True
        if player.hp <= 1 and self.id == "0":
            self.click_text("你被CRD击倒了")
            self.click_text("CRD：“啊！你们这群...真是不堪一击！”")
            self.click_text("“不过根据规则，我没有必要杀了你们...下次再会吧！”CRD向你扔来一支长矛，"
                            "你躲开后发现CRD已经消失了")
            self.victory = True
        if self.id in {"D1", "D2"} and player.hp <= 0:
            self._reset_after_dlc()
            self.victory = True

    def roll_enemy_defense(self):
        """
        回合开始的"敌方是否防御"判定。

        改动（本次需求）：从 main_fight() 提前到 prepare() 之前。
        原因：原本玩家先选完行动（防御/魔法/跳过）才知道敌人防不防，
        等于是"信息滞后"——玩家无法据此反制。提前后，玩家在准备阶段
        就能看到"XX使用了防御！"，从而决定是否改用不依赖攻击的行动。

        顺带把 D1/D2 的星空魔法增长也一并归还到这里，保持"敌方本回合
        的全部决策都发生在准备阶段之前"这一条清晰的时序。
        """
        # 星空战：魔法值增长（原本写在本回合结束）
        if self.id in {"D1", "D2"}:
            if self.id == "D1":
                self.xk_magic += 30
            else:
                self.xk_magic += 35
            if self.xk_magic >= 100:
                self.xk_magic = 100

        game.text_reader.box2.clear_text(0)
        if random.randint(0, 100) / 100 < self.enemy_res_rate:
            self.enemy_defense_mode = True
            game.text_reader.box1.add_text(f"{self.name}使用了防御！")
        else:
            self.enemy_defense_mode = False
        game.update()

    def roll_octahedron_warning(self):
        """
        星空战：把"是否使用几何八面体"的判定提前到准备回合之前，
        若触发则额外给出一条预警。

        原实现是"本回合结束后再判定并直接打伤害"，玩家完全没有反应窗口。
        现在改成：准备阶段之前先亮明，玩家可以选择防御来减免。
        注意 randint(0, 99)：原写法 randint(0, 100) 包含 100，
        导致星空魔法为 0 时仍有约 1% 概率触发（一个真实的小 bug）。
        """
        self.octahedron_incoming = False
        if self.id not in {"D1", "D2"}:
            return
        if random.randint(0, 99) + (self.xk_magic or 0) >= 100:
            self.octahedron_incoming = True
            game.text_reader.box1.add_text("星空手上的几何八面体发出了微微的光芒")
            game.update()

    def _payout(self):
        """
        稳健的胜利奖励结算，兼容 data.json 里两种写法：
          "cm + [10,50]"  -> 在区间内随机
          "cm + 50"       -> 固定 50
          "cm + 0"        -> 0（DLC 用）
        原实现只认第一种：遇到固定金额时 extract_end_list 返回 None，
        随后 self.money[0] 直接 TypeError。受影响的 battle 有
        4 / 9 / S1 / S2 / S3 / 108 / D1 / D2 共 8 场。
        """
        raw = self.money
        if not isinstance(raw, list):
            return raw
        spec = raw[0]
        rng = extract_end_list(spec)          # [a, b] 区间
        if rng and len(rng) >= 2:
            return random.randint(rng[0], rng[1])
        n = extract_end_num(spec)             # 固定金额
        return n if n is not None else 0

    def _reset_after_dlc(self):
        """
        DLC 结束后的状态复位。
        原版实现是 `json.simulate_load(f)`（不存在）后写回 load.json，
        且用的是运行期全局 data（已含战斗中的临时变化），并非"回到开头"。
        这里改为从 initial_load.json 完整复位，并且只在开关打开时真的写盘。
        """
        if RESET_ON_DLC_END:
            reset_to_initial()
            reload_save()
            make_bag_from_save()
        log("DLC 结束：状态复位（RESET_ON_DLC_END=%s）" % RESET_ON_DLC_END)

    def fight(self):
        """
        战斗主循环。

        时序（本次改动后的重点）：
            回合开始 → 公开敌方决策（是否防御 / 星空是否放几何八面体）
                     → 玩家准备（物品 / 防御 / 魔法 / 跳过）  ← 此时已有反制依据
                     → 攻击输入 → 结算
        若玩家 HP 归零，trigger_death_screen() 会抛出 PlayerDied，
        在此处捕获并结束本场战斗，交由调用方决定"回主菜单 / 回战斗前"。
        """
        self.start()
        try:
            while not self.victory:
                self.present_round()
                # 敌方本回合的决策一律在玩家进入准备环节之前公开
                self.roll_enemy_defense()
                self.roll_octahedron_warning()
                self.prepare()
                self.main_fight()
                if self.tutorial and self.round == 3:
                    self.limit_fight(10, clear_first=True)
                self.win()
                if self.id in {"0", "7"} and self.round >= 2 and random.randint(1, 3) == 1:
                    game.text_reader.box1.add_text("CRD手持长矛向你冲来！")
                    game.update()
                    sleep(0.5)
                    self.limit_fight(3.5, clear_first=True)
                if self.id == "7" and self.round == 10:
                    self.click_text("CRD：“什么？！你们居然还能挺得住，看来我要动用增援了！”")
                    self.click_text("一个短矛向你冲来！")
                    battle = Battle("8")
                    battle.fight()
                if self.id == "5":
                    game.text_reader.box1.add_text("滚轮试图加速翻滚将你们撞翻！")
                    game.update()
                    wait_for_click()
                    self.rolling(random.randint(0, 1))
                if self.id == "8" and self.round == 3:
                    game.text_reader.box1.clear_text(0)
                    self.click_text("CRD：“啊...我亲爱的短矛，快给他们整点炫酷的东西！”")
                    self.click_text("短矛张牙舞爪的向你袭来！")
                    sleep(0.5)
                    for _seg in range(4):
                        # 连续多段攻击：只有第一段清空，之后不再重复清
                        self.limit_fight(1.8, clear_first=(_seg == 0))
                    self.limit_fight(1.6)
                if self.id == "13":
                    if self.multi_attack == 1:
                        self.click_text("机械木马背上的炮口向你的方向倾斜了大量的散弹，请迅速防御！")
                        for _seg in range(3):
                            # 连续多段攻击：只有第一段清空，之后不再重复清
                            self.limit_fight(3.5, clear_first=(_seg == 0))
                if self.id in {"D1", "D2"}:
                    # 几何八面体：判定已提前到准备阶段之前（roll_octahedron_warning），
                    # 这里只负责结算。玩家若在预警后选择防御，可以减免伤害。
                    if getattr(self, "octahedron_incoming", False):
                        xk = self.xk_magic or 0
                        raw = xk if self.id == "D1" else xk * 2
                        # 需求：防御时几何八面体伤害 × 0.7（原为减半）
                        dmg = int(raw * 0.7) if self.defense_mode else raw
                        self.click_text(f"星空使用了几何八面体！你受到了{dmg}点伤害！")
                        player.sub_hp_0(dmg)
                        self.xk_magic = 0
                    hurt = random.randint(10, 25)
                    if self.id == "D1" and random.randint(1, 4) == 1:
                        self.click_text(f"星空进行了偷袭！你受到了{hurt}点伤害！")
                        player.sub_hp_0(hurt)
                    if self.id == "D2" and random.randint(1, 3) == 1:
                        self.click_text(f"星空进行了偷袭！你受到了{hurt}点伤害！")
                        player.sub_hp_0(hurt)
                self.win()
        except PlayerDied:
            # 玩家阵亡：结束本场战斗，由调用方决定后续（DLC 回主菜单）
            self.victory = True
            self.player_died = True

    def rolling(self, mode):
        """
        滚轮小游戏。
        原版靠 clock.tick(60) 推进，但期间不调用 game.update()，画面是"冻"的
        （只在最后刷新）。这里改为每帧走 pump.frame()，并顺手把 current_style
        的初始化补上（原版 mode==1 首次回车会 NameError）。
        """
        view_lis = ["#  ", " # ", "  #", "   #", "    #", "     #", "      #"]
        win_pos = random.randint(0, 6)
        k = 0
        current_style = view_lis[0]
        elapsed = 0.0
        is_updating = True
        confirm_delay = 100
        cycle_ms = random.randint(220, 260)
        if mode == 1:
            cycle_ms = random.randint(160, 200)
        game.text_reader.box1.add_text("当滚轮滚到蓝色位置时按下回车！")
        game.update()
        game.text_reader.box1.add_text(" ")
        while True:
            dt = game.pump.frame()
            for event in game.pump.poll_events():
                if event.type == pygame.KEYDOWN and event.key == pygame.K_RETURN:
                    is_updating = False
                    game.update()
                    if k != win_pos:
                        game.text_reader.box1.delete_last_line()
                        game.text_reader.box1.add_text(current_style)
                        game.text_reader.box1.add_text("你试图停下滚轮，却不小心被滚轮甩飞了！")
                        game.update()
                        wait_for_click()
                        if mode == 0:
                            player.sub_hp_1(10)
                        else:
                            player.sub_hp_1(30)
                        return False
                    else:
                        game.pump.sleep_ms(confirm_delay)
                        game.text_reader.box1.delete_last_line()
                        stripped = current_style[2:]
                        game.text_reader.box1.add_text(stripped)
                        game.text_reader.box1.add_text("你和星空协力把滚轮停了下来，滚轮的抗性被削弱了！")
                        self.enemy_norm_res += 0.1
                        self.enemy_def_res += 0.1
                        game.update()
                        wait_for_click()
                        return True
            if is_updating:
                elapsed += dt
                if elapsed >= cycle_ms:
                    elapsed = 0.0
                    current_style = view_lis[k]
                    k = (k + 1) % len(view_lis)
                    game.text_reader.box1.delete_last_line()
                    text = ("/b" + current_style) if k == win_pos else current_style
                    game.text_reader.box1.add_text(text)


# ============================================================================
# 8. 剧情阅读器
# ============================================================================

class Text_reader:
    def __init__(self, box1, box2, box3):
        self.box1 = box1
        self.box2 = box2
        self.box3 = box3
        self.pos = "28"
        self.auto_next = False
        self.sleep_until = 0
        self.story = copy.deepcopy(trd_data["story"][data["path"][len(data["path"]) - 1]])

    def choice_exist_check(self):
        return isinstance(self.story, dict) and "choice" in self.story

    def battle_exist_check(self):
        return isinstance(self.story, dict) and "battle" in self.story

    def read_story(self):
        if isinstance(self.story, list):
            # 章节里有 "id": [ {...}, "v12132", {...} ] 这种数组式节点，
            # 原版没有处理，会直接 TypeError。这里退化为取第一个 dict 节点。
            self.story = next((x for x in self.story if isinstance(x, dict)), {"message": [], "to": True})

        if len(self.story["message"]) != 0:
            first = self.story["message"][0]
            if isinstance(first, list):
                # 【内联条件消息】形如 ["文本A", "条件", "文本B"]：
                # 条件成立显示 文本A，否则显示 文本B（剧本 node 191 就是这么用的）。
                # 选定后把该元素替换成选中的字符串，避免条件状态变化导致文本跳变。
                if len(first) >= 3 and isinstance(first[1], str):
                    self.story["message"][0] = first[0] if cond_ok(first[1]) else first[2]
                elif first:
                    self.story["message"][0] = first[0]
                else:
                    self.story["message"].pop(0)
                self.read_story()
                game.update()
            elif first and (first[0] == "/" or first[len(first) - 1] == "/"):
                self.special_text(first)
            else:
                self.box1.add_text(first)
                self.story["message"].pop(0)
        else:
            if self.choice_exist_check():
                p = 0
                while p < len(self.story["choice"]):
                    if type(self.story["choice"][p]) == list or type(self.story["to"][p]) == list:
                        self.special_choice(self.story["choice"][p], self.story["to"][p], p)
                    p += 1
                s = ""
                for i in range(len(self.story["choice"])):
                    s += f"{chr(65 + i)}.{self.story['choice'][i]} "
                self.box1.add_text(s)
                self.story["choice"] = []
            else:
                if get_dict(self.story, "battle", None) is not None:
                    battle = Battle(str(get_dict(self.story, "battle", None)))
                    battle.fight()
                if type(self.story["to"]) == list:
                    if self.story["to"][1] in data["path"]:
                        self.story["to"] = self.story["to"][0]
                    else:
                        self.story["to"] = self.story["to"][2]
                self.pos = str(self.story["to"])
                if self.pos not in trd_data["story"]:
                    self.box1.add_text("【本章剧本到此结束】")
                    return
                self.story = copy.deepcopy(trd_data["story"][self.pos])
        if not self.story["message"]:
            safe_gc()

    def special_choice(self, choice, to, p):
        """
        选项/跳转的条件分支处理。

        统一走 cond_ok()，支持：v 记录 / i 道具 / a 攻击 / h 血量 / m·c 金钱，
        以及 ! 取反、| 或、& 与。

        历史问题：原实现用 `data["path"]`（剧情节点 id 列表）去比对
        "v200"/"i0"/"!c50" 这类条件字符串，永远匹配不上，导致所有条件分支
        恒定走"不成立"那一支。现改为统一的 cond_ok()。
        """
        if type(choice) == list:
            if len(choice) == 2:
                ok = cond_ok(choice[1]) if isinstance(choice[1], str) \
                    else (str(choice[1]) in records_list())
                if ok:
                    self.story["choice"][p] = choice[0]
                else:
                    self.story["choice"].pop(p)
                    self.story["to"].pop(p)
        if type(to) == list:
            # 原版没有判断长度就取 to[1]，遇到短列表会 IndexError
            if len(to) == 3 and type(to[1]) == str:
                self.story["to"][p] = to[0] if cond_ok(to[1]) else to[2]
            elif len(to) == 3 and type(to[1]) == int:
                # 形如 [13, <数字>, 1013]：数字视为节点/标记，语义未定 -> 取保守分支
                self.story["to"][p] = to[2]
            elif len(to) >= 2:
                self.story["to"][p] = to[0]
            else:
                self.story["to"][p] = to[0] if to else True

    def special_text(self, text):
        if "record" in text:
            # 跨剧情打点：剧本里写 "/record v200" 即可把 "v200" 记进
            # load.json 的 records 列表（幂等，重复触发不会重复添加）
            tag = text.split("record", 1)[1].strip()
            tag = tag.split()[0] if tag.split() else ""
            if tag:
                if add_record(tag):
                    save_records()
                    self.box2.add_text(f"（记录：{tag}）")
            self.story["message"].pop(0)
        elif "get" in text:
            bag.items.append(sec_data["items"][extract_end_num(text)]["id"])
            k = sec_data["items"][extract_end_num(text)]["name"]
            self.box2.add_text(f"你获得了{k}！")
            self.story["message"].pop(0)
        elif "remove" in text:
            if sec_data["items"][extract_end_num(text)]["id"] in bag.items:
                bag.items.remove(sec_data["items"][extract_end_num(text)]["id"])
                k = sec_data["items"][extract_end_num(text)]["name"]
                self.box2.add_text(f"你消耗了{k}！")
                self.story["message"].pop(0)
        elif "health" in text:
            # 剧情扣血锁 1 血（按需求：不在剧情里把玩家打死），提示文案保持原样
            if extract_end_num(text) <= 0:
                player.sub_hp_1(-extract_end_num(text))
                self.box2.add_text(f"你被扣除了{-extract_end_num(text)}点血量")
            if extract_end_num(text) > 0:
                player.add_hp(extract_end_num(text))
                self.box2.add_text(f"你恢复了{extract_end_num(text)}点血量")
            self.story["message"].pop(0)
        elif "cm" in text:
            delta = extract_end_num(text)
            player.money += delta
            if delta >= 0:
                self.box2.add_text(f"你得到了{delta}CM币！")
            else:
                self.box2.add_text(f"你失去了{-delta}CM币！")
            self.story["message"].pop(0)
        elif "sleep" in text:
            sleep(extract_end_float(text))
            self.story["message"].pop(0)
            self.read_story()
        elif "dodge" in text:
            name = get_substring(text)
            text = remove_substring(text)
            hurt = extract_end_num(text)
            self.dodge(hurt, name)
            self.story["message"].pop(0)
        elif "bridge" in text:
            self.bridge(text)
            self.story["message"].pop(0)
        elif "shop" in text:
            num = extract_end_num(text)
            self._shop(num)
            self.story["message"].pop(0)
        else:
            self.box1.add_text(text[1:])
            self.story["message"].pop(0)
            game.update()
            self.read_story()

    def _shop(self, num):
        shop = sec_data["shop"][str(num)]
        game.text_reader.box1.clear_text(0)
        game.text_reader.box1.add_text(f"欢迎来到{shop['name']}！（按Z退出）")

        def render_list(choose):
            for i in range(len(shop["items"])):
                s = "/y" if i == choose - 1 else ""
                s += str(i + 1)
                s += " " + sec_data["items"][int(shop["items"][i])]["name"]
                price = shop["price"][shop["items"][i]]
                s += "：" + str(price[0] if type(price) == list else price) + "CM币"
                game.text_reader.box1.add_text(s)

        choose = 1
        render_list(choose)
        game.text_reader.box2.clear_text(0)
        game.text_reader.box2.add_text(sec_data["items"][int(shop["items"][choose - 1])]["description"])
        game.update()
        while True:
            for event in game.pump.poll_events():
                if event.type != pygame.KEYDOWN:
                    continue
                game.text_reader.box2.clear_text(0)
                game.text_reader.box1.clear_text(0)
                item_id = shop["items"][choose - 1]
                price = shop["price"][item_id]
                if event.key == pygame.K_DOWN and choose < len(shop["items"]):
                    choose += 1
                    game.text_reader.box2.add_text(sec_data["items"][int(shop["items"][choose - 1])]["description"])
                if event.key == pygame.K_UP and choose > 1:
                    choose -= 1
                    game.text_reader.box2.add_text(sec_data["items"][int(shop["items"][choose - 1])]["description"])
                if event.key == pygame.K_RETURN:
                    owned = any(ids_match(item_id, x) for x in bag.items)
                    owned = owned or ids_match(item_id, player.weapon) or ids_match(item_id, player.armor)
                    if owned and type(price) == list:
                        game.text_reader.box2.add_text("你已经拥有这件装备了，不能重复购买哦")
                    else:
                        prize = price[0] if type(price) == list else price
                        if prize <= player.money:
                            player.money -= prize
                            bag.items.append(int(item_id))
                            game.text_reader.box2.add_text(
                                f"你购买了{sec_data['items'][int(item_id)]['name']}!")
                        else:
                            game.text_reader.box2.add_text("你的钱不够！")
                if event.key == pygame.K_z:
                    return
                game.view_status()
                game.text_reader.box1.add_text(f"欢迎来到{shop['name']}")
                render_list(choose)
                game.update()
            game.pump.frame()

    def dodge(self, hurt, name):
        self.box1.add_text(f"请输入字母以躲避{name}的攻击！")
        game.update()
        player_fight = get_input_line(5, game.text_reader, None, {"A", "B", "C", "D"})
        enemy_fight = generate_weighted_string({"A": 1, "B": 1, "C": 1, "D": 1}, 5)
        enemy_hurt_list = ["BA", "CB", "DC", "AD"]
        game.text_reader.box1.add_text(f"{name}攻击是{enemy_fight}")
        game.update()
        wait_for_click()
        enemy_hurt_count = 0
        for i in range(min(len(enemy_fight), len(player_fight))):
            if player_fight[i] + enemy_fight[i] in enemy_hurt_list:
                enemy_hurt_count += hurt
        game.text_reader.box2.add_text(f"{name}对你造成了{enemy_hurt_count}点伤害！")
        player.sub_hp_1(enemy_hurt_count)
        game.update()
        wait_for_click()

    def bridge(self, s):
        """翻转地板桥。改为每帧刷新（原来画面在转动期间是冻结的）。"""
        view_lis = ["A  ", " B ", "  C", "   D", "    E", "     F"]
        style = ["ABC", "ACBC", "ABCB", "CBA", "ACAB", "CDBAEFA", "ACADFEB", "BDBDACFE", "CABDEDF"]
        user_input = ""
        j = 0
        k = 0
        s = get_substring(s)
        game.text_reader.box1.add_text(" ")
        elapsed = 0.0
        is_updating = True
        confirm_delay = 100
        cycle_ms = random.randint(300, 600)
        if "G" in s:
            cycle_ms = random.randint(250, 400)
        while True:
            dt = game.pump.frame()
            for event in game.pump.poll_events():
                if event.type != pygame.KEYDOWN or event.key != pygame.K_RETURN:
                    continue
                is_updating = False
                current_k = k
                current_style = style[ord(s[j]) - 65]
                current_char = current_style[current_k] if 0 <= current_k < len(current_style) else current_style[0]
                game.text_reader.box1.delete_last_line()
                game.text_reader.box1.add_text(view_lis[ord(current_char) - 65])
                game.update()
                user_input += current_char
                if len(user_input) > 1:
                    if user_input[-1] != user_input[-2]:
                        game.text_reader.box1.delete_last_line()
                        game.text_reader.box1.add_text(view_lis[ord(current_char) - 65])
                        game.update()
                        wait_for_click()
                        j = 0
                        k = 0
                        for i in range(len(user_input)):
                            game.text_reader.box1.delete_last_line()
                        user_input = ""
                    else:
                        game.pump.sleep_ms(confirm_delay)
                        j += 1
                        k = 0
                else:
                    game.pump.sleep_ms(confirm_delay)
                if j == len(s) - 1:
                    for _ in range(len(s)):
                        game.text_reader.box1.delete_last_line()
                    for c in user_input:
                        game.text_reader.box1.add_text(view_lis[ord(c) - 65])
                    game.text_reader.box1.add_text("你通过了桥！")
                    wait_for_click()
                    return
                game.text_reader.box1.add_text(" ")
                is_updating = True
                elapsed = 0.0
            if is_updating:
                elapsed += dt
                if elapsed >= cycle_ms:
                    elapsed = 0.0
                    current_style = style[ord(s[j]) - 65]
                    k = (k + 1) % len(current_style)
                    game.text_reader.box1.delete_last_line()
                    game.text_reader.box1.add_text(view_lis[ord(current_style[k]) - 65])


# ============================================================================
# 9. 主控
# ============================================================================

class Game:
    def __init__(self):
        pygame.init()
        self.screen = pygame.display.set_mode((1200, 800))
        self.running = True
        self.images = {}
        self.layers = {}
        self.clock = pygame.time.Clock()
        self.fps = FPS
        self.mouse_pos = (0, 0)
        self.click = False
        self.game_state = "start"
        self.text_box = None
        self.text_box2 = None
        self.text_box3 = None
        self.text_reader = None
        self.pump = Pump(self, self.fps)
        self.images["title"] = pygame.image.load(str(BASE_DIR / "images/title.png")).convert_alpha()
        self.text_box_hidden = False
        self.menu_font = None

    def font(self, size=20):
        if self.menu_font is None:
            self.menu_font = self.pump.font(str(BASE_DIR / "font/普通字体.ttf"), size)
        return self.menu_font

    def toggle_text_box_visible(self):
        self.text_box_hidden = not self.text_box_hidden
        self.pump.invalidate()

    # ---- 菜单（统一走 pump 的事件源） ----
    def _menu(self, title_list):
        font = self.font()
        k = 0

        def redraw():
            pygame.draw.rect(self.screen, (0, 0, 0), (500, 500, 800, 800))
            self.screen.blit(self.images["title"], (80, 60))
            for i, label in enumerate(title_list):
                color = (255, 255, 0) if i == k else (255, 255, 255)
                self.screen.blit(font.render(label, True, color), (550, 600 + i * 30))
            pygame.display.flip()

        redraw()
        while True:
            for event in self.pump.poll_events():
                if event.type == pygame.KEYDOWN:
                    if event.key == pygame.K_DOWN:
                        k = (k + 1) % len(title_list)
                    elif event.key == pygame.K_UP:
                        k = (k - 1) % len(title_list)
                    elif event.key == pygame.K_RETURN:
                        return k
                    redraw()
            self.pump.sleep_ms(8)

    def _clear_boxes(self):
        """清空三个文本框，回主菜单前调用，避免残留上一场的战斗文本。"""
        for box in (self.text_box, self.text_box2, self.text_box3):
            if box is not None:
                box.clear_text(0)
        self.pump.invalidate()
        self.update()

    def _dlc_auto_equip(self):
        """
        DLC 出战前自动把背包里的武器/护甲穿上。
        只改运行期内存状态；调用方会在 DLC 结束后用 player.restore() 还原，
        因此不会写入存档，也不影响主游戏里的角色装备。
        """
        equipped = []
        for iid in list(bag.items):
            if iid in (player.weapon, player.armor):
                continue
            if get_dict(sec_data["items"][iid], "weapon", False):
                player.weapon_equip(iid)
                equipped.append(sec_data["items"][iid]["name"])
            elif get_dict(sec_data["items"][iid], "armor", False):
                player.armor_equip(iid)
                equipped.append(sec_data["items"][iid]["name"])
        if equipped:
            print(f"[DLC] 已自动装备：{'、'.join(equipped)}  -> att={player.att} "
                  f"res={player.norm_res}/{player.def_res}", flush=True)

    def dlc(self):
        """
        返回 True 表示"回主菜单"，False 表示"返回上一级/退出"。
        DLC 战斗中阵亡时会回到主菜单，便于立即重复挑战。
        """
        title_list = ["ZERO VS 星 空（简 单 版）", "ZERO VS 星 空（困 难 版）", "返 回 界 面", "退 出 游 戏"]
        while True:
            k = self._menu(title_list)
            if k in {0, 1}:
                try:
                    snapshot = _load_json_lenient(BASE_DIR / "load.json")
                    (BASE_DIR / "simulate_load.json").write_text(
                        json.dumps(snapshot, indent=4, ensure_ascii=False), encoding="utf-8")
                except Exception as e:                      # noqa: BLE001
                    print(f"[警告] 战前快照写入失败：{e}")

                # ---- DLC 是"带装备的挑战"，先记下主游戏状态，打完完整还原 ----
                dlc_snapshot = player.snapshot()

                bag.items = [7, 7, 6, 6, 20, 21]
                # DLC 设计上就是要带武器打的，避免玩家因为
                # 不知道要按 Z 进背包而带着 att=10 硬碰 320 血的星空。
                self._dlc_auto_equip()
                self.toggle_text_box_visible()
                self.view_status()
                self.view_item()
                self.view_status()
                pygame.display.flip()
                battle = Battle("D1" if k == 0 else "D2")
                try:
                    battle.fight()
                except PlayerDied:
                    battle.player_died = True
                finally:
                    # 无论胜、负、阵亡，都把主游戏角色还原回去
                    player.restore(dlc_snapshot)
                    self.pump.invalidate()

                self.toggle_text_box_visible()      # 恢复文本框显示
                if battle.player_died:
                    game.text_reader.box1.add_text(
                        f"你在与星空的战斗中倒下了。（第{battle.round}回合）")
                    game.text_reader.box1.add_text("点击后回到主菜单，可再次挑战。")
                    game.update()
                    wait_for_click()
                    self._clear_boxes()
                    self.toggle_text_box_visible()  # 隐藏文本框，准备显示菜单
                    return True                     # 回主菜单
                return False
            if k == 2:
                return False
            if k == 3:
                pygame.quit()
                sys.exit(0)

    def start(self):
        title_list = ["新 的 游 戏", "继 续 游 戏", "游 玩 DLC", "退 出 游 戏"]
        while True:
            k = self._menu(title_list)
            if k == 0:
                reset_to_initial()
                reload_save()
                make_bag_from_save()
                player.__init__()
                self.text_reader = Text_reader(self.text_box, self.text_box2, self.text_box3)
                self.pump.invalidate()
                self.toggle_text_box_visible()
                return
            if k == 1:
                self.toggle_text_box_visible()
                return
            if k == 2:
                # DLC 返回 True 表示回到主菜单：continue 让菜单重新显示
                if self.dlc():
                    continue
            if k == 3:
                pygame.quit()
                sys.exit(0)

    def run(self):
        while self.running:
            self.view_status()
            for event in self.pump.poll_events():
                if event.type == pygame.QUIT:
                    self.running = False
                elif event.type == pygame.MOUSEBUTTONDOWN:
                    self.text_reader.read_story()
                elif event.type == pygame.KEYDOWN:
                    if event.key == pygame.K_z:
                        self.view_item()
                    elif event.key in (pygame.K_SPACE, pygame.K_RETURN):
                        # 需求：需要点击推进的文本，也能用空格/回车推进
                        self.text_reader.read_story()
                    elif self.text_reader.choice_exist_check() and len(self.text_reader.story["choice"]) == 0:
                        x = set()
                        for i in range(len(self.text_reader.story["to"])):
                            x.add(chr(ord("A") + i))
                        player_choose = get_input_line(1, game.text_reader, None, x)
                        if player_choose == "":
                            continue
                        self.text_reader.pos = str(self.text_reader.story["to"][ord(player_choose) - 65])
                        if self.text_reader.pos not in trd_data["story"]:
                            self.text_reader.box1.add_text("【本章到此结束】")
                            continue
                        self.text_reader.story = copy.deepcopy(trd_data["story"][self.text_reader.pos])
                        self.text_reader.read_story()
            self.update()

    def main_game(self):
        self.text_box = ScrollableTextBox(
            str(BASE_DIR / "images/main_block.png"), 220, 40,
            font_path=str(BASE_DIR / "font/普通字体.ttf"), font_size=14, layer=2)
        self.text_box2 = ScrollableTextBox(
            str(BASE_DIR / "images/sd_block.png"), 220, 500,
            font_path=str(BASE_DIR / "font/普通字体.ttf"), font_size=14, layer=2)
        self.text_box3 = ScrollableTextBox(
            str(BASE_DIR / "images/td_block.png"), 830, 150,
            font_path=str(BASE_DIR / "font/普通字体.ttf"), font_size=14, layer=2)
        self.text_reader = Text_reader(self.text_box, self.text_box2, self.text_box3)
        self.toggle_text_box_visible()
        self.start()
        self.run()

    def view_status(self):
        #view_status是祖宗之法不可避免（
        self.text_reader.box3.clear_text(0)
        weapon_name = ""
        armor_name = ""
        if player.weapon != -1:
            weapon_name = sec_data["items"][player.weapon]["name"]
        if player.armor != -1:
            armor_name = sec_data["items"][player.armor]["name"]
        self.text_reader.box3.add_text(f"HP：{player.hp}", False)
        self.text_reader.box3.add_text(f"ATT：{player.att}", False)
        self.text_reader.box3.add_text(f"正常RES：{player.norm_res}", False)
        self.text_reader.box3.add_text(f"防御RES：{player.def_res}", False)
        self.text_reader.box3.add_text(f"CM币：{player.money}", False)
        self.text_reader.box3.add_text(f"武器：{weapon_name}", False)
        self.text_reader.box3.add_text(f"防具：{armor_name}", False)
        self.update()

    def view_item(self):
        choose = 1
        self.text_reader.box1.clear_text(0)
        self.text_reader.box1.add_text(f"背包容量{len(bag.items)}/{bag.volume}")
        for i in range(len(bag.items)):
            s = "/y" if i == choose - 1 else ""
            s += str(i + 1) + " " + sec_data["items"][bag.items[i]]["name"]
            self.text_reader.box1.add_text(s)
        self.text_reader.box2.clear_text(0)
        if len(bag.items) != 0:
            self.text_reader.box2.add_text(sec_data["items"][bag.items[choose - 1]]["description"])
        self.update()
        while True:
            for event in self.pump.poll_events():
                if event.type != pygame.KEYDOWN:
                    continue
                self.text_reader.box2.clear_text(0)
                self.text_reader.box1.clear_text(0)
                if event.key == pygame.K_DOWN and choose < len(bag.items):
                    choose += 1
                    self.text_reader.box2.add_text(sec_data["items"][bag.items[choose - 1]]["description"])
                if event.key == pygame.K_UP and choose > 1:
                    choose -= 1
                    self.text_reader.box2.add_text(sec_data["items"][bag.items[choose - 1]]["description"])
                if event.key == pygame.K_RETURN and bag.items:
                    cur = bag.items[choose - 1]
                    if get_dict(sec_data["items"][cur], "weapon", False) or get_dict(sec_data["items"][cur], "armor", False):
                        self.text_reader.box2.add_text(f"你装备了{sec_data['items'][cur]['name']}！")
                        if get_dict(sec_data["items"][cur], "weapon", False):
                            player.weapon_equip(cur)
                        else:
                            player.armor_equip(cur)
                        choose = max(1, choose - 1)
                        if bag.items:
                            self.text_reader.box2.add_text(sec_data["items"][bag.items[choose - 1]]["description"])
                if event.key == pygame.K_z:
                    return
                self.view_status()
                self.text_reader.box1.add_text(f"背包容量{len(bag.items)}/{bag.volume}")
                for i in range(len(bag.items)):
                    s = "/y" if i == choose - 1 else ""
                    s += str(i + 1) + " " + sec_data["items"][bag.items[i]]["name"]
                    self.text_reader.box1.add_text(s)
                self.update()
            self.pump.frame()

    def _handle_events(self):
        pass

    def update(self):
        self.pump.frame()

    def check_click(self, x1, x2, y1, y2, mouse_pos):
        if x1 <= mouse_pos[0] <= x2 and y1 <= mouse_pos[1] <= y2:
            self.mouse_pos = (-1, -1)
            return True
        return False

    def _update_screen(self):
        self.screen.fill((0, 0, 0))
        self._render_layers()
        pygame.display.flip()

    def add_image_to_layer(self, img_name, position, layer=0):
        self.layers.setdefault(layer, []).append((img_name, position))

    def _render_layers(self):
        for layer in sorted(self.layers.keys()):
            for img_name, pos in self.layers[layer]:
                if img_name in self.images:
                    self.screen.blit(self.images[img_name], pos)

    def clear_layer(self, layer=None):
        if layer is None:
            self.layers = {}
            keep_keys = [k for k in self.images.keys() if "bg" in k or "bd" in k or "border" in k]
            self.images = {k: self.images[k] for k in keep_keys}
        elif layer in self.layers:
            self.layers[layer] = []

    def text_view(self, text, font_, size, colour, position):
        font_name = pygame.font.match_font(font_) or pygame.font.get_default_font()
        title_font = pygame.font.Font(font_name, size)
        title_textImage = title_font.render(text, True, colour)
        self.screen.blit(title_textImage, position)
        pygame.display.update(position + (title_textImage.get_size()))


#注：这里是deepseek帮忙写代码的时候加的smoke，对代码编写没什么用但暂时予以保留
def _smoke():
    """
    --smoke 模式：用 SDL dummy 驱动跑一遍关键路径，不打开窗口。
    覆盖：存档装载、章节容错解析、非阻塞输入的"逐键回显 / 提交 / 超时 / 退格"、
          一次完整战斗回合（数值与胜负判定）。
    """
    os.environ.setdefault("SDL_VIDEODRIVER", "dummy")
    os.environ.setdefault("SDL_AUDIODRIVER", "dummy")

    ok = True

    def check(label, cond, extra=""):
        nonlocal ok
        mark = "PASS" if cond else "FAIL"
        if not cond:
            ok = False
        print(f"[{mark}] {label} {extra}")

    # --- 装载 ---
    load_all()
    check("load.json 解析", isinstance(data, dict) and "hp" in data)
    check("data.json 解析", len(sec_data["items"]) == 76, f"items={len(sec_data['items'])}")
    check("chapter1 节点数", len(trd_data["story"]) == 439, f"nodes={len(trd_data['story'])}")

    c2 = load_chapter(2, warn=False)
    check("chapter2 容错加载（带 // 注释的 .txt）", len(c2["story"]) > 0, f"nodes={len(c2['story'])}")
    c3 = load_chapter(3, warn=False)
    check("chapter3 加载", len(c3["story"]) > 0, f"nodes={len(c3['story'])}")

    # --- 构建游戏对象 ---
    global bag, player, game
    bag = Bag()
    player = Player()
    game = Game()
    game.text_box = ScrollableTextBox(str(BASE_DIR / "images/main_block.png"), 220, 40,
                                      font_path=str(BASE_DIR / "font/普通字体.ttf"), font_size=14, layer=2)
    game.text_box2 = ScrollableTextBox(str(BASE_DIR / "images/sd_block.png"), 220, 500,
                                       font_path=str(BASE_DIR / "font/普通字体.ttf"), font_size=14, layer=2)
    game.text_box3 = ScrollableTextBox(str(BASE_DIR / "images/td_block.png"), 830, 150,
                                       font_path=str(BASE_DIR / "font/普通字体.ttf"), font_size=14, layer=2)
    game.text_reader = Text_reader(game.text_box, game.text_box2, game.text_box3)
    check("Game/Text_reader 构建", game.text_reader is not None)

    # --- 非阻塞输入：逐键回显 / 提交 / 退格 / 超时 / 倒计时可见性 ---
    def scripted(seq, n, limit=None, allow_short=False, chars=None, probe=False):
        """
        脚本化输入：pump.script 里的按键由输入循环逐帧取出，
        这样输入循环能观察到中间态（倒计时、回显），而不是一次吃光全部按键。
        """
        chars = chars or {"A", "B", "C", "D"}
        game.pump.script = list(seq)
        ti = TextInput(n, chars, allow_short, limit, prompt=None, echo=game.text_box)
        try:
            ret = ti.run()
        finally:
            game.pump.script = None
            game.pump._cache.clear()
        return (ret, ti) if probe else ret

    game.text_box.clear_text(0)
    game.text_box.add_text("请输入你的攻击！")
    ret, ti = scripted("DDAAA\r", 5, probe=True)
    check("非阻塞输入：5 键提交", ret == "DDAAA", f"got={ret!r}")
    # 注意："/y" 是颜色标记，add_text 会消费它（颜色另存于 raw_text_colors）。
    # 契约（keep_prompt_on_submit=True，与原版观感一致）：
    #   提交后框内 = 提示行 + 本次提交内容；上一次输入的过程行不会残留
    check("输入回显：提交后 = 提示行 + 提交内容",
          game.text_box.raw_text == ["请输入你的攻击！", "DDAAA"],
          f"box1={game.text_box.raw_text!r}")
    check("普通输入提交后为白色（原版行为，不可刷成黄色）",
          game.text_box.raw_text_colors[-1] == (255, 255, 255),
          f"colors={game.text_box.raw_text_colors!r}")

    # 关键回归项：连续两次输入，正文/提示绝不能被第二次输入误删
    # （旧实现按"行内容/行数"回退，第二次输入会把上一次的输出一起删掉）
    game.text_box.clear_text(0)
    game.text_box.add_text("正文第一行")
    game.text_box.add_text("请输入你的攻击！")
    r1 = scripted("DDAAA\r", 5)
    mid = list(game.text_box.raw_text)
    r2 = scripted("AABBB\r", 5)
    end = list(game.text_box.raw_text)
    check("连续输入：第一次结果正确", r1 == "DDAAA", f"r1={r1!r} mid={mid!r}")
    check("连续输入：第二次结果正确", r2 == "AABBB", f"r2={r2!r} end={end!r}")
    check("连续输入：历史行（正文）不被误删",
          end[:2] == ["正文第一行", "请输入你的攻击！"],
          f"mid={mid!r} end={end!r}")
    check("连续输入：提示行不重复堆叠（只保留一份）",
          end.count("请输入你的攻击！") == 1, f"end={end!r}")
    check("连续输入：两次提交内容都完整保留（同屏日志）",
          end[-1] == "AABBB" and "DDAAA" in end, f"end={end!r}")

    # 格式错误：脚本化输入 4 个字母 + 回车，脚本耗尽后由限时收尾。
    # 断言语义：内容必须保留、且绝不能以 4 个字母"成功提交"。
    game.text_box.clear_text(0)
    game.text_reader.box2.clear_text(0)
    ret, ti = scripted(["A", "A", "B", "B", "\r"], 5, limit=0.5,
                       allow_short=False, probe=True)
    check("非阻塞输入：格式错误被拒绝提交且内容保留",
          ti.input_str == "AABB", f"input_str={ti.input_str!r} ret={ret!r}")
    check("格式错误提示写入 box2",
          any("格式错误" in x for x in game.text_reader.box2.raw_text),
          f"box2={game.text_reader.box2.raw_text!r}")

    # 退格
    game.text_box.clear_text(0)
    ret = scripted("AB\bC\r", 1)
    check("非阻塞输入：退格后提交", ret == "C", f"got={ret!r}")

    # 超时（无人输入时应到点返回，而不是卡死）
    game.text_box.clear_text(0)
    t0 = t.perf_counter()
    ret = scripted([""], 5, limit=0.4, allow_short=True)
    dt = t.perf_counter() - t0
    # 倒计时从"提示出现"即开始（本次改动），因此约 limit 秒后就应超时返回；
    # 死限（REACTION_GRACE_S + limit）只是兜底，不该被触及。
    check("限时输入：从提示出现即开始计时，且无输入也会按时超时返回",
          ret == "" and 0.3 <= dt <= 1.2,
          f"got={ret!r} dt={dt:.2f}s（期望约 0.4s，而非兜底的 1.9s）")

    # 限时输入：按键后倒计时必须可见，且期间画面持续刷新
    game.text_box.clear_text(0)
    game.text_box.add_text("请输入你的攻击！")
    pumped_before = game.pump.logic_time_ms
    ret, ti = scripted("DDDDD" + "A" * 30, 5, limit=1.0, allow_short=True, probe=True)
    check("限时输入：倒计时行被渲染",
          any("剩余时间" in x for x in ti.timer_probe), f"probe={ti.timer_probe[:3]!r}")
    check("限时输入：倒计时为无格式纯文本（按需求去掉颜色）",
          all(x.startswith("剩余时间") for x in ti.timer_probe),
          f"probe={ti.timer_probe[:3]!r}")
    check("限时输入：超时返回已输入内容", ret == "DDDDD", f"got={ret!r}")
    check("限时输入期间画面在持续刷新",
          game.pump.logic_time_ms - pumped_before > 200,
          f"logic_time_ms +{game.pump.logic_time_ms - pumped_before}")

    # --- 战斗：一轮完整流程（教学战，敌人固定 AABBB） ---
    game.text_box.clear_text(0)
    game.pump._cache.clear()
    b = Battle("T1")
    check("Battle(T1) 构建", b.name == "训练木马", f"hp={b.enemy_hp} att={b.enemy_att}")

    # wait_for_click 需要鼠标事件：用一个后台"自动点击器"持续供给，
    # 模拟玩家不停点击（不用主线程等待，避免自检因等待点击而阻塞）。
    autocl = {"run": True}

    def _auto_click():
        while autocl["run"]:
            pygame.event.post(pygame.event.Event(pygame.MOUSEBUTTONDOWN, pos=(100, 100), button=1))
            t.sleep(0.004)

    thc = threading.Thread(target=_auto_click, daemon=True)
    thc.start()
    hp_before = player.hp
    b.round = 0
    game.pump.script = ["B", "\r", "", ""]                 # prepare: 选择防御
    b.present_round()
    b.prepare()
    game.pump.script = ["D", "D", "A", "A", "A", "\r"]     # main_fight: 输入攻击
    b.main_fight()
    game.pump.script = None
    autocl["run"] = False
    thc.join(timeout=1.0)
    check("一轮战斗流程可跑通（防御 + 输入 + 结算）", b.defense_mode is True,
          f"enemy_hp={b.enemy_hp} player_hp={player.hp}(起{hp_before}) tp={b.tp}")
    check("防御回合不结算我方伤害", b.enemy_hp == 60, f"enemy_hp={b.enemy_hp}")

    # --- 克制链：DDAAA 对 AABBB 应构成 5 次克制 ---
    player_fight, enemy_fight = "DDAAA", "AABBB"
    hurt_list = ["AB", "BC", "CD", "DA"]
    hits = sum(1 for i in range(5) if player_fight[i] + enemy_fight[i] in hurt_list)
    check("克制链判定：DDAAA vs AABBB = 5 次克制", hits == 5, f"hits={hits}")

    # --- 渲染回归：每帧都必须真的把内容画到屏幕上 ---
    # 曾经出现过"内容未变就跳过整个绘制"的写法，导致第 2 帧起全黑；
    # 这里用像素采样把这个不变量固化下来。
    game.text_box.clear_text(0)
    game.text_box.add_text("黑暗")
    game.text_box.add_text("无边的黑暗")
    game.text_box_hidden = False

    def nonblack_samples():
        return sum(1 for x in range(0, 1200, 10) for y in range(0, 800, 10)
                   if game.screen.get_at((x, y))[:3] != (0, 0, 0))

    game.update()
    first = nonblack_samples()
    for _ in range(4):                    # 连续多帧：第 2 帧起最容易暴露该缺陷
        game.update()
    later = nonblack_samples()
    check("渲染：首帧有内容", first > 0, f"非黑采样点={first}")
    check("渲染：后续帧仍有内容（图层每帧都重新登记）", later == first and later > 0,
          f"首帧={first} 第5帧={later}")
    check("渲染：文本框背景确实画上去了",
          game.screen.get_at((300, 100))[:3] != (0, 0, 0),
          f"px(300,100)={game.screen.get_at((300, 100))[:3]!r}")

    # --- 配色约定：只有限时攻击的输入是黄色 ---
    game.text_box.clear_text(0)
    game.text_box.add_text("请输入你的攻击！")
    game.pump.script = list("DD\r")
    TextInput(2, {"A", "B", "C", "D"}, False, 5.0, prompt=None, echo=game.text_box,
              echo_color="/y").run()
    game.pump.script = None
    check("限时输入提交后为黄色（黄色=限时攻击的信号）",
          game.text_box.raw_text_colors[-1] == (255, 255, 0),
          f"colors={game.text_box.raw_text_colors!r}")

    # --- 数据一致性 ---
    bad_battles = []
    for k, v in sec_data["battle"].items():
        e = v.get("enemy") if isinstance(v, dict) else None
        if e is None:
            continue          # 如 E1：只有奖励与开关，没有敌人
        for one in (e if isinstance(e, list) else [e]):
            if not isinstance(one, int) or not (0 <= one < len(sec_data["enemy"])):
                bad_battles.append((k, one))
    check("battle 表引用的敌人编号均有效", not bad_battles, f"异常={bad_battles!r}")
    check("道具 id 连续", [it["id"] for it in sec_data["items"]] == list(range(76)))

    pygame.quit()
    # 打印本次运行所依据的源码指纹，避免"改了文件却跑了旧进程"这类误判
    digest = hashlib.sha1(Path(__file__).read_bytes()).hexdigest()[:10]
    print(f"\n=== SMOKE {'全部通过' if ok else '存在失败项'} | 源码指纹 {digest} ===")
    return 0 if ok else 1


# ============================================================================
# 11. 入口
# ============================================================================

def main():
    global bag, player, game
    if SMOKE_TEST:
        return _smoke()
    load_all()
    bag = Bag()
    player = Player()
    game = Game()
    game.main_game()
    return 0


if __name__ == "__main__":
    sys.exit(main())


# ============================================================================
# CHANGELOG（相对 ATE.py）
# ============================================================================
# A. 实时交互重构（核心）
#    A1. 新增 Pump：全程序唯一的事件源 + 帧刷新 + 计时 + 图像/字体/文本缓存。
#        取代原版 9 处分散的 pygame.event.get() 和 4 处 pygame.event.clear()。
#        玩家提前敲下的按键/点击不再被丢弃（原来的"按了没反应"）。
#    A2. get_input_line 重写为非阻塞 TextInput：
#        - 输入期间每帧刷新，倒计时以 0.1s 粒度显示（/r 红色告急）
#        - 计时从"第一次有效按键"起算，不再从进入函数起算（修正时间被吃掉）
#        - 提交失败只提示，不再清空已输入内容
#        - 支持 ESC 主动放弃提交
#        - 支持提交优先于超时的判定顺序
#    A3. 用 pump.sleep() 取代 6 处 t.sleep()：过场等待期间画面仍刷新、退出仍响应。
#    A4. rolling / bridge / _shop / view_item：等待期间改为持续 pump.frame()，
#        小游戏不再是"黑屏卡住 -> 突然刷新"。
#    A5. 文本渲染缓存 + "内容未变则跳过重绘"：省掉每帧对全部中文行的
#        font.render。三个文本框各自独立缓存。
#    A6. 字体与背景图全局缓存（原版每次新建文本框都重新加载 Font/load 图片）。
#
# B. 确凿崩溃修复
#    B1. random.choice("AAAAA","BBBBB",...) 多参数 -> 传列表（原为 TypeError）。
#    B2. json.simulate_load(f) 不存在 -> 改为统一的 _reset_after_dlc()。
#    B3. special_choice 里 to[1] 的 IndexError（短列表）、以及
#        "health"/"money" 分支被错误嵌在 "item" 分支内导致永远不生效。
#    B4. Player.__init__ 中先设 max_hp 再设 hp，消除钳位时读不到属性的风险。
#    B5. Player.weapon_equip/armor_equip 里对全局 bag 的隐式依赖 -> 显式 self.bag。
#    B6. rolling/bridge 中 current_style 可能未定义 -> 初始化。
#    B7. _shop 购买提示的 off-by-one（shop['items'][choose] 越界）。
#    B8. add_text 内联 f-string 里嵌套同种引号 -> 改为单引号，兼容性更好。
#    B9. sub_hp_0/1 收到 0 伤害时不再触发死亡判定。
#
# C. 剧本与存档加载
#    C1. chapter2/3 容错加载：支持 chapterN.json / .txt / 无后缀，
#        并容忍 // 注释与尾随逗号（chapter2.txt 原本无法解析）。
#    C2. reset_to_initial() 从 initial_load.json 复位，而不是用运行期 data。
#    C3. 剧本节点缺失或为 list 时不崩，改为提示"剧本到此结束"。
#
# D. 保守保留 / 有意不改
#    D1. 剧情、数值、战斗规则、UI 布局、文案一律未改。
#    D2. 整体仍是"阻塞式调用链"（wait_for_click / get_input_line 在调用点阻塞），
#        但阻塞期间画面与计时已经正常工作。若后续要加"战斗中途插剧情 / 存档回想"，
#        建议再做一次框架级重构（把 fight/prepare 改成状态机）。
#    D3. RESET_ON_DLC_END 默认 False：原版会在 DLC 结束时用 initial_load.json
#        覆盖 load.json（即删档回开头），需要该行为时请把开关打开。
