"""
К-Афиша: автопостинг афиш мероприятий Кореи в Telegram. Бесплатно.

Источники (без ключей):
  • Melon Ticket и YES24 Ticket — анонсы открытия продаж (концерты, мюзиклы,
    фанмитинги, классика, шоу) с датами, ценами и числом просмотров;
  • KINTEX, COEX, BEXCO — выставки, авто/мото/авиа шоу, ярмарки, фестивали;
  • Google News по ключевым словам — диджеи, авиашоу, поп-апы, открытия мест
    отдыха, сезонное (горнолыжные курорты, аквапарки, фестивали цветения).

ИИ (Gemini, бесплатный ключ) оставляет только мероприятия, пишет пост на живом
русском с датой/временем, местом, ценой, ссылкой на билеты и хэштегами городов.
Популярные события публикуются сразу, в первую очередь.
"""

import base64
import hashlib
import hmac
import html
import io
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

# ======================= НАСТРОЙКИ =======================
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
CHANNEL = os.environ.get("CHANNEL", "@k_afiisha")
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "")
# Kakao Local API (бесплатно): по названию площадки находит точный адрес, как Kakao Map
KAKAO_REST_KEY = os.environ.get("KAKAO_REST_KEY", "")
GEMINI_MODELS = os.environ.get("GEMINI_MODELS",
                               "gemini-flash-latest,gemini-flash-lite-latest")
# остальные доступные модели (Gemma и др.) бот находит сам — см. model_list()
GEMINI_TIMEOUT = 60
USE_GOOGLE_SEARCH = True     # уточнять детали через поиск Google внутри Gemini (если доступно)

MODE = os.environ.get("MODE", "events")      # events | seasonal
MAX_POSTS_PER_RUN = 2        # обычных постов за запуск
MAX_HOT_POSTS_PER_RUN = 4    # популярных (публикуются сверх обычного лимита)
YES24_LIST_SIZE = 80         # сколько последних анонсов YES24 читать (свежих бывает мало, особенно в выходные)
MAX_CHECKS_PER_RUN = 5       # сколько событий отдавать ИИ за запуск (бережём бесплатный лимит)
HOT_SCORE = 75               # с какой оценки событие может быть «горячим» (много просмотров анонса и т.п.)
PAUSE_BETWEEN_POSTS = int(os.environ.get("PAUSE_BETWEEN_POSTS", "60"))
EXPO_DAYS_AHEAD = 45         # выставки публикуем, когда до начала ≤ 45 дней
MIN_DAYS_LEFT = 1            # не публиковать, если до последнего дня события меньше стольких дней (1 = в последний день не постим)
MARK_FINISHED_AFTER_DAYS = 1 # через сколько дней после последнего дня события пометить пост «завершилось»
FINISHED_MARK = "❌ <b>Мероприятие завершилось</b>"
GENERATE_IMAGES = False      # картинки только с официальных афиш; генерацию не используем
STATE_FILE = "seen.json"

# Поиск новостей: (запрос, приоритет). Сезонные добавляются по месяцу ниже.
NEWS_QUERIES = [
    ("티켓 오픈 내한공연", 70), ("내한 공연 확정", 70), ("티켓 예매 오픈 콘서트", 55),
    ("DJ 공연 페스티벌", 50), ("뮤직 페스티벌 라인업", 55), ("에어쇼 개최", 50),
    ("모터쇼 개최", 50), ("모빌리티쇼", 50), ("모터사이클쇼", 50), ("오토살롱", 45),
    ("박람회 개최 관람객", 35), ("팝업스토어 오픈", 35), ("뷰티 박람회", 40),
    ("패션위크 서울", 45), ("마스터클래스 개최", 35), ("오케스트라 공연 예매", 40),
    ("필하모닉 내한", 55), ("축제 개최 일정", 40), ("개장 관광객 테마파크", 40),
    ("신규 오픈 복합문화공간", 35), ("불꽃축제", 60),
]
SEASONAL_QUERIES = {
    (11, 12, 1, 2, 3): [("스키장 개장", 65), ("스키장 시즌권 할인", 55), ("눈썰매장 개장", 50),
                        ("빙어축제", 50), ("얼음축제 개막", 50), ("크리스마스 마켓", 45),
                        ("빛축제 개막", 45), ("아이스링크 개장", 45)],
    (4, 5): [("벚꽃축제 개막", 60), ("꽃축제 개막", 50)],
    (6, 7, 8): [("워터파크 개장", 65), ("워터파크 할인", 55), ("해수욕장 개장", 55),
                ("물놀이 축제", 45)],
    (9, 10): [("단풍 축제", 50), ("가을 축제 개막", 45), ("불꽃축제", 60)],
}
# Заголовки, которые точно не афиша — отсеиваем без траты лимита ИИ
TITLE_BLACKLIST = ["발매", "컴백", "앨범", "음원", "뮤직비디오", "뮤비", "차트", "별세", "사망",
                   "기부", "결혼", "열애", "논란", "소송", "주가", "실적", "선거", "대통령",
                   "Taipei", "Tokyo", "Bangkok", "Manila", "Jakarta", "Singapore", "Hong Kong",
                   "Macau", "Osaka", "타이베이", "도쿄", "방콕", "싱가포르", "마카오", "오사카",
                   "유학박람회", "채용", "세미나", "포럼", "학술", "심포지엄"]
# Домены, ссылкам на которые можно доверять как на покупку билетов/бронирование
TRUSTED_LINK_DOMAINS = ["ticket.melon.com", "ticket.yes24.com", "tickets.interpark.com",
                        "nol.yanolja.com", "ticketlink.co.kr", "kintex.com", "coex.co.kr",
                        "bexco.co.kr", "go.kr", "or.kr", "ticket.11st.co.kr",
                        "booking.naver.com", "m.booking.naver.com"]
TICKET_DOMAINS = ["ticket.melon.com", "ticket.yes24.com", "tickets.interpark.com", "nol.yanolja.com",
                  "ticketlink.co.kr"]
# Домены СМИ, блогов и соцсетей — это не «официальная ссылка на билеты»
NOT_OFFICIAL = (r"news|daum\.net|naver\.com$|blog|tistory|youtube|youtu\.be|wikipedia|namu\.wiki|"
                r"chosun|joongang|donga|hani\.co|yna\.co|yonhap|kbs|mbc|sbs|jtbc|mk\.co|hankyung|"
                r"edaily|newsis|news1|heraldcorp|koreaherald|koreatimes|ytn|vertexaisearch|google\.|"
                r"stnsports|sports\.|sportsseoul|sportalkorea|osen|xportsnews|tenasia|dispatch|insight\.co|"
                r"wikitree|isplus|ilgan|mydaily|spotv|tvreport|munhwa|segye|kmib|hankookilbo|nocutnews|"
                r"asiae|inews24|ajunews|sedaily|fnnews|instagram|facebook|twitter|threads|x\.com$")
# =========================================================

KST = timezone(timedelta(hours=9))
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36",
      "Accept-Language": "ko-KR,ko;q=0.9"}


def now_kst():
    return datetime.now(KST)


def log(*args):
    print(now_kst().strftime("%H:%M:%S"), *args, flush=True)


# ---------- сеть ----------
def http(url, data=None, timeout=30, max_bytes=6_000_000, headers=None):
    """GET/POST с жёстким лимитом общего времени. Возвращает (bytes, charset, final_url)."""
    deadline = time.time() + timeout
    body = None
    h = dict(UA)
    if headers:
        h.update(headers)
    if data is not None:
        body = urllib.parse.urlencode(data).encode() if isinstance(data, dict) else data
        h.setdefault("Content-Type", "application/x-www-form-urlencoded; charset=UTF-8")
    req = urllib.request.Request(url, data=body, headers=h)
    with urllib.request.urlopen(req, timeout=min(timeout, 20)) as r:
        charset = r.headers.get_content_charset()
        final_url = r.geturl()
        chunks, size = [], 0
        while True:
            if time.time() > deadline:
                raise TimeoutError(f"слишком долго: {url}")
            c = r.read(65536)
            if not c:
                break
            chunks.append(c)
            size += len(c)
            if size > max_bytes:
                break
    return b"".join(chunks), charset, final_url


def decode(raw, charset=None):
    for enc in [charset, "utf-8", "cp949", "euc-kr"]:
        if not enc:
            continue
        try:
            return raw.decode(enc)
        except (LookupError, UnicodeDecodeError):
            pass
    return raw.decode("utf-8", errors="ignore")


def get_text(url, data=None, timeout=30, headers=None):
    raw, cs, _ = http(url, data=data, timeout=timeout, headers=headers)
    return decode(raw, cs)


def post_json(url, payload, headers=None, timeout=60):
    req = urllib.request.Request(url, data=json.dumps(payload).encode(),
                                 headers={"Content-Type": "application/json", **(headers or {})})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


def strip_tags(page):
    page = re.sub(r"(?is)<(script|style|noscript|svg).*?</\1>", " ", page)
    page = re.sub(r"(?i)<br\s*/?>|</p>|</li>|</div>|</tr>|</h\d>", "\n", page)
    text = html.unescape(re.sub(r"<[^>]+>", " ", page))
    text = re.sub(r"[ \t\r\f\v]+", " ", text)
    return re.sub(r"\n\s*\n+", "\n", text).strip()


def og_image(page, base):
    m = re.search(r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)', page, re.I) \
        or re.search(r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:image', page, re.I)
    return urllib.parse.urljoin(base, html.unescape(m.group(1))) if m else None


# Заглушки сайтов (логотип, общая картинка для соцсетей) — это не афиша
GENERIC_IMG = re.compile(r"/common/|logo|sns\.|default|noimg|no_img|share|blank|placeholder|favicon|"
                         r"icon|thumbnailator|bakho|og_img|og-image|/themes/|/assets/|/bg[_\-.]", re.I)
# Признаки загруженной картинки конкретного события (афиша/постер)
POSTER_IMG = re.compile(r"imageView\.do|thumImg\.do|posterUpload|wp-content/uploads|PerfBlog|"
                        r"BoardNotice|/upload|poster|atchmnfl|fileDown", re.I)


def poster_image(page, base, fallback=None):
    """Официальная афиша со страницы события: og:image, если это не заглушка сайта,
    иначе первая загруженная картинка события на странице, иначе картинка из списка событий."""
    og = og_image(page, base)
    if og and not GENERIC_IMG.search(og):
        return og
    for src in re.findall(r"""<img[^>]+src=["']([^"']+)["']""", page, re.I):
        s = html.unescape(src)
        if POSTER_IMG.search(s) and not GENERIC_IMG.search(s):
            return re.sub(r"([?&]w=)\d+", r"\g<1>1200", urllib.parse.urljoin(base, s))  # крупная версия
    if fallback and not GENERIC_IMG.search(fallback):
        return fallback
    return None


def first_dates(text):
    """Все даты вида 2026.11.20 / 2026-11-20 / 2026년 11월 20일 в тексте."""
    out = []
    for y, mo, d in re.findall(r"(20\d\d)\s*[.\-/년]\s*(\d{1,2})\s*[.\-/월]\s*(\d{1,2})", text):
        try:
            out.append(datetime(int(y), int(mo), int(d), tzinfo=KST))
        except ValueError:
            pass
    return out


# ---------- источники ----------
def src_melon():
    page = get_text("https://ticket.melon.com/csoon/ajax/listTicketOpen.htm",
                    data={"orderType": "0", "pageIndex": "1", "schGcode": "GENRE_ALL",
                          "schText": "", "schDt": ""},
                    headers={"Referer": "https://ticket.melon.com/csoon/index.htm",
                             "X-Requested-With": "XMLHttpRequest"})
    items = []
    for li in re.findall(r"(?s)<li>(.*?)</li>", page):
        m = re.search(r'detail\.htm\?csoonId=(\d+)"\s+class="tit">\s*(.*?)</a>', li, re.S)
        if not m:
            continue
        cid, title = m.group(1), strip_tags(m.group(2))
        views = re.search(r'txt_review">([\d,]+)<', li)
        views = int(views.group(1).replace(",", "")) if views else 0
        img = re.search(r'<img src=\s*"([^"]+)"', li)
        img = re.sub(r"/melon/resize/.*$", "", img.group(1)) if img else None
        items.append({"key": f"melon:{cid}", "source": "Melon Ticket", "title": title,
                      "url": f"https://ticket.melon.com/csoon/detail.htm?csoonId={cid}",
                      "image": img, "views": views, "kind": "ticket",
                      "score": 50 + 8 * math.log10(views + 1)})
    return items


def src_yes24():
    page = get_text("https://ticket.yes24.com/New/Notice/Ajax/axList.aspx",
                    data={"page": "1", "size": str(YES24_LIST_SIZE), "genre": "", "province": "",
                          "order": "1", "searchType": "All", "searchText": ""},
                    headers={"Referer": "https://ticket.yes24.com/New/Notice/NoticeMain.aspx",
                             "X-Requested-With": "XMLHttpRequest"})
    items = []
    for n, tr in enumerate(re.findall(r"(?s)<tr>(.*?)</tr>", page)):
        m = re.search(r'href="#id=(\d+)">(.*?)</a>', tr, re.S)
        if not m:
            continue
        bid = m.group(1)
        title = strip_tags(re.sub(r"<span[^>]*>.*?</span>", "", m.group(2)))
        tds = re.findall(r"(?s)<td>(.*?)</td>", tr)
        views = int(re.sub(r"\D", "", strip_tags(tds[-1])) or 0) if tds else 0
        score = 48 + 8 * math.log10(views + 1)
        if n >= 20:     # старые анонсы: просмотры накопились за время, не считаем их «горячими»
            score = min(score, 56)   # но выше большинства новостей: у анонсов есть официальная ссылка
        items.append({"key": f"yes24:{bid}", "source": "YES24 Ticket", "title": title,
                      "url": f"https://ticket.yes24.com/New/Notice/NoticeMain.aspx#id={bid}",
                      "yes24_id": bid, "views": views, "kind": "ticket", "score": score})
    return items


def _expo_item(prefix, src, ident, title, url, text_around):
    dates = first_dates(text_around)
    start = dates[0] if dates else None
    score = 30
    if re.search(r"모터|모빌리티|오토|자동차|바이크|모터사이클|에어쇼|항공|드론|게임|로봇|AI|테크|"
                 r"패션|뷰티|코스메틱|헤어|네일|캠핑|커피|와인|푸드|디저트|펫|반려|아트페어|"
                 r"페스티벌|축제|마켓|콘서트|쇼|전시회|박람회|페어|엑스포|EXPO|SHOW|FAIR", title, re.I):
        score += 20
    if re.search(r"컨퍼런스|세미나|포럼|학회|총회|심포지엄|심포지움|시상식|설명회|유학|채용|교육생|"
                 r"기업|바이어|수출|상담회|B2B|협회|위원회|\[конференция\]", title, re.I):
        score -= 40
    return {"key": f"{prefix}:{ident}", "source": src, "title": title, "url": url,
            "start": start.isoformat() if start else None, "kind": "expo", "score": score}


def src_kintex():
    t = now_kst()
    url = ("https://www.kintex.com/web/ko/event/list.do?pageIndex=1&pageUnit=60"
           f"&searchStartDt={t:%Y-%m-%d}&searchEndDt={t + timedelta(days=120):%Y-%m-%d}")
    page = re.sub(r"(?s)<!--.*?-->", "", get_text(url))
    items = []
    for m in re.finditer(r"fnView\('\./view\.do',\s*(\d+)\);\"(.*?)</a>", page, re.S):
        seq, chunk = m.group(1), m.group(2)
        label = re.search(r'event-label-ko">([^<]+)<', chunk)
        alt = re.search(r'<img[^>]+src="([^"]+)"[^>]+alt="([^"]*)"', chunk)
        if not alt:
            continue
        title = html.unescape(alt.group(2)).split("/")[0].strip()
        if label and label.group(1).strip() in ("회의", "컨벤션", "기타행사"):
            title += " [конференция]"
        it = _expo_item("kintex", "KINTEX (Гоян)", seq, title,
                        f"https://www.kintex.com/web/ko/event/view.do?seq={seq}", html.unescape(alt.group(2)))
        it["image"] = urllib.parse.urljoin("https://www.kintex.com/", html.unescape(alt.group(1)))
        lines = [l.strip() for l in strip_tags(chunk).split("\n") if l.strip()]
        hall = next((l for l in lines if re.match(r"^(전시홀|제\d\s*전시장|그랜드볼룸|회의실|컨벤션|이벤트홀|야외)", l)), "")
        it["place_ko"] = ("킨텍스 " + hall).strip()
        items.append(it)
    return items


def src_coex():
    t = now_kst()
    items = []
    for p in (1, 2, 3, 4):
        url = ("https://www.coex.co.kr/event/full-schedules/?var_page=%d&search_start_date=%s"
               "&search_end_date=%s&list_type=LIST" % (p, f"{t:%Y.%m.%d}",
                                                       f"{t + timedelta(days=120):%Y.%m.%d}"))
        page = get_text(url)
        found = 0
        for m in re.finditer(r"""<a\s[^>]*href=["']?(https?://www\.coex\.co\.kr/exhibitions/[^"'?\s>]+)"""
                             r"[^>]*>(.*?)</a>", page, re.S):
            link, chunk = m.group(1), m.group(2)
            title = re.search(r"""<h4[^>]*>(.*?)</h4>""", chunk, re.S)
            cate = re.search(r"""BlogEventItemCont-cate[^"']*["']>(.*?)</p>""", chunk, re.S)
            date = re.search(r"""BlogEventItemCont-date["']>(.*?)</div>""", chunk, re.S) or \
                re.search(r"(20\d\d\.\d\d\.\d\d\s*-\s*20\d\d\.\d\d\.\d\d)", chunk)
            img = re.search(r"""<img[^>]+src=["']([^"']+)["']""", chunk)
            if not title:
                continue
            title = strip_tags(title.group(1))
            if cate and strip_tags(cate.group(1)) == "Convention":
                title += " [конференция]"
            slug = link.rstrip("/").rsplit("/", 1)[-1]
            if any(i["key"] == f"coex:{slug[-80:]}" for i in items):
                continue
            it = _expo_item("coex", "COEX (Сеул)", slug[-80:], title, link + "/",
                            strip_tags(date.group(1)) if date else "")
            it["image"] = img.group(1) if img else None
            hall = re.search(r"""BlogEventItemCont-hall["']>(.*?)</div>""", chunk, re.S)
            it["place_ko"] = ("코엑스 " + strip_tags(hall.group(1))).strip() if hall else "코엑스"
            items.append(it)
            found += 1
        if not found:
            break
    return items


def src_bexco():
    page = get_text("https://www.bexco.co.kr/kor/CMS/EventScheduleMgr/list.do?mCode=MN214")
    items, seen = [], set()
    for m in re.finditer(r"""href=["']?[^"'>]*EventScheduleMgr/view\.do\?[^"'>]*?event_seq=(\d+)[^>]*>"""
                         r"(.*?)</a>", page, re.S):
        seq, chunk = m.group(1), m.group(2)
        if seq in seen:
            continue
        seen.add(seq)
        title = re.search(r"""class=["']subject["']>(.*?)</span>""", chunk, re.S)
        kind = re.search(r"""class=["']eventIcon[^"']*["']>(.*?)</span>""", chunk, re.S)
        date = re.search(r"""class=["']date["']>(.*?)</span>""", chunk, re.S)
        img = re.search(r"""<img[^>]+src=["']([^"']+)["']""", chunk)
        if not title:
            continue
        title = strip_tags(title.group(1))
        if kind and strip_tags(kind.group(1)) in ("회의", "기타"):
            title += " [конференция]"
        it = _expo_item("bexco", "BEXCO (Пусан)", seq, title,
                        f"https://www.bexco.co.kr/kor/CMS/EventScheduleMgr/view.do?mCode=MN214&event_seq={seq}",
                        strip_tags(date.group(1)) if date else "")
        if img and "noimg" not in img.group(1):
            it["image"] = urllib.parse.urljoin("https://www.bexco.co.kr/", img.group(1))
        place = re.search(r"""class=["']place["']>(.*?)</span>""", chunk, re.S)
        place = re.sub(r"\s+", " ", strip_tags(place.group(1))) if place else ""
        it["place_ko"] = place if place.startswith("누리마루") else ("벡스코 " + place).strip()
        items.append(it)
    return items


def src_news():
    month = now_kst().month
    queries = list(NEWS_QUERIES)
    for months, qs in SEASONAL_QUERIES.items():
        if month in months:
            queries += [(q, s) for q, s in qs]
    items = []
    for q, score in queries:
        url = ("https://news.google.com/rss/search?q=" + urllib.parse.quote(q + " when:2d")
               + "&hl=ko&gl=KR&ceid=KR:ko")
        try:
            raw, _, _ = http(url, timeout=20)
            root = ET.fromstring(raw)
        except Exception as e:
            log("  поиск новостей не удался:", q, e)
            continue
        for it in root.iter("item"):
            title = (it.findtext("title") or "").strip()
            link = (it.findtext("link") or "").strip()
            guid = (it.findtext("guid") or link)[-60:]
            src = it.find("source")
            items.append({"key": "news:" + guid, "source": (src.text if src is not None else "новости"),
                          "title": re.sub(r"\s+-\s+[^-]+$", "", title), "url": link,
                          "kind": "seasonal" if any(q == s for qs in SEASONAL_QUERIES.values()
                                                    for s, _ in qs) else "news",
                          "score": score, "query": q})
    return items


SOURCES = [("Melon Ticket", src_melon), ("YES24 Ticket", src_yes24), ("KINTEX", src_kintex),
           ("COEX", src_coex), ("BEXCO", src_bexco), ("Google News", src_news)]


# ---------- подробности события ----------
def gnews_real_url(url):
    """Google News прячет адрес статьи; пробуем получить настоящий."""
    gid = urllib.parse.urlparse(url).path.rsplit("/", 1)[-1]
    page = get_text(f"https://news.google.com/rss/articles/{gid}", timeout=20)
    sg = re.search(r'data-n-a-sg="([^"]+)"', page)
    ts = re.search(r'data-n-a-ts="([^"]+)"', page)
    if not (sg and ts):
        return None
    inner = (f'["garturlreq",[["X","X",["X","X"],null,null,1,1,"US:en",null,1,null,null,null,'
             f'null,null,0,1],"X","X",1,[1,1,1],1,1,null,0,0,null,0],"{gid}",{ts.group(1)},'
             f'"{sg.group(1)}"]')
    body = "f.req=" + urllib.parse.quote(json.dumps([[["Fbv4je", inner, None, "generic"]]]))
    raw, cs, _ = http("https://news.google.com/_/DotsSplashUi/data/batchexecute",
                      data=body.encode(), timeout=20)
    txt = decode(raw, cs)
    part = json.loads(txt.split("\n\n")[1])
    return json.loads(part[0][2])[1]


def candidate_links(page, base):
    links = []
    for href, label in re.findall(r'<a[^>]+href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', page, re.S):
        u = urllib.parse.urljoin(base, html.unescape(href))
        if not u.startswith("http"):
            continue
        dom = urllib.parse.urlparse(u).netloc.lower()
        lab = strip_tags(label)[:60]
        if any(dom.endswith(d) for d in TRUSTED_LINK_DOMAINS) or re.search(
                r"예매|예약|티켓|booking|ticket|공식|홈페이지", lab + u, re.I):
            if u not in [l for l, _ in links]:
                links.append((u, lab))
    return links[:15]


def fetch_details(it):
    """Возвращает (текст, картинка, [официальные ссылки])."""
    if it["source"] == "YES24 Ticket":
        page = get_text("https://ticket.yes24.com/New/Notice/Ajax/axRead.aspx",
                        data={"bId": it["yes24_id"], "genre": "", "province": "", "order": "1"},
                        headers={"Referer": "https://ticket.yes24.com/New/Notice/NoticeMain.aspx",
                                 "X-Requested-With": "XMLHttpRequest"})
        imgs = re.findall(r"""<img[^>]+src=["']([^"']+\.(?:jpg|jpeg|png|gif)[^"']*)["']""", page, re.I)
        img = next((urllib.parse.urljoin("https://ticket.yes24.com/", s) for s in imgs
                    if not GENERIC_IMG.search(s)), None)        # без заглушки «нет изображения»
        perf = re.search(r'(https?://ticket\.yes24\.com/Perf/\d+)', page)
        links = [perf.group(1)] if perf else []
        if not links:                                   # ссылка на страницу билетов спрятана в JS-вызове
            pid = re.search(r"GetSiteDetailURL\((\d+)\)", page)
            if pid:
                links = [f"https://ticket.yes24.com/Perf/{pid.group(1)}"]
        return strip_tags(page)[:7000], img, links + [it["url"]]

    url = it["url"]
    if it["source"] not in ("Melon Ticket",) and "news.google.com" in url:
        real = None
        try:
            real = gnews_real_url(url)
        except Exception as e:
            log("  адрес статьи не расшифрован:", e)
        if not real:
            return "", None, []
        url = real
        it["article_url"] = real
    page = get_text(url)
    img = poster_image(page, url, it.get("image"))
    text = strip_tags(page)
    if it["kind"] in ("ticket", "expo"):
        return text[:7000], img, [it["url"]]
    return text[:7000], img, [u for u, _ in candidate_links(page, url)]


# ---------- адрес для навигатора ----------
# Адреса выставочных центров — дословно из подвала их официальных сайтов (проверено 16.11.2026).
# Применяются ТОЛЬКО к залам, которые точно находятся по этому адресу.
CENTER_ADDRESSES = [
    (r"^코엑스(?!.*마곡)", "서울특별시 강남구 영동대로 513"),
    (r"^벡스코\s*(제1전시장|컨벤션홀|오디토리움|전관)", "부산광역시 해운대구 APEC로 55"),
]
SIDO = (r"(?:서울특별시|부산광역시|대구광역시|인천광역시|광주광역시|대전광역시|울산광역시|"
        r"세종특별자치시|경기도|강원특별자치도|강원도|충청북도|충청남도|전북특별자치도|전라북도|"
        r"전라남도|경상북도|경상남도|제주특별자치도|서울|부산|대구|인천|광주|대전|울산|세종|경기|"
        r"강원|충북|충남|전북|전남|경북|경남|제주)")
ROAD_ADDR = re.compile(SIDO + r"\s+[가-힣]+(?:시|군|구)(?:\s+[가-힣]+(?:구|군))?(?:\s+[가-힣0-9]+(?:읍|면))?"
                       r"\s+[가-힣0-9A-Za-z]+(?:로|길)(?:\s*\d+[가-힣]*(?:로|길))?\s*\d+(?:-\d+)?")


def squash(t):
    return re.sub(r"\s+", " ", t or "").strip()


def verbatim(fragment, text):
    """Фрагмент засчитывается, только если он дословно есть в официальном тексте."""
    f = squash(fragment)
    return bool(f) and f in squash(text)


def find_address(text, venue):
    """Адрес берём, только если он стоит СРАЗУ после названия площадки или метки «장소/공연장소»
    (в пределах 80 символов) и рядом нет признаков адреса компании/организатора.
    Если таких адресов нет или они разные — None (тогда даём название места)."""
    t = squash(text)
    anchors = [m.end() for m in re.finditer(r"공연\s*장소|행사\s*장소|장\s*소\s*[:：]|공연장\s*주소|공연장\s*위치", t)]
    if venue and len(venue) >= 2:
        anchors += [m.end() for m in re.finditer(re.escape(venue), t)]
    found = set()
    for a in anchors:
        window = t[a:a + 80]
        for m in ROAD_ADDR.finditer(window):
            before = window[:m.start()]
            if re.search(r"본사|사업자|사업장|고객센터|대표|통신판매|회사|주최|주관|기획사|문의", before):
                continue
            found.add(m.group(0).strip())
    return found.pop() if len(found) == 1 else None


def venue_from_text(text):
    m = re.search(r"(?:공연\s*장소|공연장|장\s*소|행사\s*장소)\s*[:：]\s*([^\n/|·]{2,60})", text)
    return squash(m.group(1)) if m else None


# Город по-русски → как он пишется в корейском адресе (для проверки, что Kakao нашёл место в нужном городе)
SIDO_RU = {"Сеул": "서울", "Пусан": "부산", "Инчхон": "인천", "Тэгу": "대구", "Тэджон": "대전",
           "Кванджу": "광주", "Ульсан": "울산", "Сечжон": "세종", "Кёнгидо": "경기", "Гоян": "고양",
           "Сувон": "수원", "Сонам": "성남", "Пхаджу": "파주", "Канвондо": "강원", "Чеджу": "제주",
           "Чханвон": "창원", "Пхохан": "포항", "Кёнджу": "경주", "Чонджу": "전주", "Чхонан": "천안",
           "Каннын": "강릉", "Сокчхо": "속초", "Пхёнчхан": "평창", "Ёсу": "여수", "Кимхэ": "김해",
           "Ансан": "안산", "Йонъин": "용인", "Чхунчхон": "춘천", "Вонджу": "원주", "Чхонджу": "청주",
           "Мокпхо": "목포", "Сунчхон": "순천", "Тхонъён": "통영", "Кочже": "거제", "Чинджу": "진주",
           "Кунсан": "군산", "Андон": "안동", "Хвасон": "화성", "Пучхон": "부천"}


def _norm(t):
    return re.sub(r"[\W_]+", "", (t or "").lower())


# Название зала внутри здания: «3·15아트홀 대극장» → здание «3·15아트홀»
HALL_SUFFIX = re.compile(r"\s+(?:대극장|중극장|소극장|대공연장|중공연장|소공연장|공연장|대강당|소강당|강당|"
                         r"블랙|화이트|레드|[A-Za-z]\s*씨어터|\d+\s*관|[A-Za-z]\s*홀|\d+\s*홀|\d+층)$")


def venue_base(venue):
    v = squash(venue)
    while True:
        b = HALL_SUFFIX.sub("", v).strip()
        if b == v or len(b) < 2:
            return v
        v = b


def _prefix(a, b):
    n = 0
    while n < min(len(a), len(b)) and a[n] == b[n]:
        n += 1
    return n


def _kakao_search(query):
    url = "https://dapi.kakao.com/v2/local/search/keyword.json?size=15&query=" + urllib.parse.quote(query)
    raw, _, _ = http(url, timeout=15, headers={"Authorization": f"KakaoAK {KAKAO_REST_KEY}"})
    return json.loads(raw.decode()).get("documents", [])


def kakao_lookup(venue, region_hint=None):
    """Ищем площадку в Kakao Map и берём её дорожный адрес — только при однозначном совпадении:
    название на карте = название из афиши (или здание, в котором этот зал), место — культурное
    (концертный зал, театр, выставочный центр), город совпадает, и у всех совпадений один адрес."""
    if not (KAKAO_REST_KEY and venue):
        return None
    base = venue_base(venue)
    # здание = первое слово («블루스퀘어 신한카드홀» → «블루스퀘어»), если это не город/улица-район
    words = squash(venue).split()
    first = words[0] if len(words) > 1 and len(_norm(words[0])) >= 3 and not vague_place(words[0]) else ""
    docs = []
    try:
        for q in dict.fromkeys([squash(venue), base] + ([first] if first else [])):
            docs += _kakao_search(q)
    except Exception as e:
        log("  Kakao: поиск не удался:", str(e)[:120])
        return None
    nv, nb, nf = _norm(venue), _norm(base), _norm(first)
    culture = re.compile(r"문화|예술|공연|극장|아트|홀|컨벤션|전시|체육|경기장|대학|공원|센터")

    def similar(d):
        name = _norm(d.get("place_name"))
        if len(name) < 3:
            return False
        if name in (nv, nb) or (len(name) >= 4 and name in nv):
            return True
        if nf and name == nf and (d.get("category_group_code") == "CT1"
                                  or culture.search(d.get("category_name", ""))):
            return True                          # само здание, в котором находится зал
        # то же здание под немного другим названием (3·15아트홀 ↔ 3·15아트센터) — только культурные места
        return (_prefix(name, nb) >= max(4, len(nb) - 2)
                and (d.get("category_group_code") == "CT1" or culture.search(d.get("category_name", ""))))

    cands = [d for d in docs if similar(d)]
    if region_hint:
        cands = [d for d in cands if region_hint in (d.get("road_address_name") or d.get("address_name") or "")]

    def addr_set(lst):
        s = {(d.get("road_address_name") or d.get("address_name") or "").strip() for d in lst}
        s.discard("")
        return s

    addrs = addr_set(cands)
    if len(addrs) > 1:                         # несколько мест с таким названием — оставляем только культурные
        only = [d for d in cands if d.get("category_group_code") == "CT1"
                or culture.search(d.get("category_name", ""))]
        if len(addr_set(only)) == 1:
            cands, addrs = only, addr_set(only)
    if len(addrs) == 1:
        a = addrs.pop()
        log(f"  Kakao: «{venue}» → {a} (на карте: {cands[0].get('place_name')}, совп. {len(cands)})")
        return a
    seen_v = "; ".join(f"{d.get('place_name')} [{d.get('category_name', '')[-20:]}] @ "
                       f"{d.get('road_address_name') or d.get('address_name')}" for d in cands[:4])
    log(f"  Kakao: «{venue}» — однозначного совпадения нет (вариантов адреса: {len(addrs)}) {seen_v}")
    return None


CITIES_KO = set("""서울 부산 대구 인천 광주 대전 울산 세종 경기 강원 충북 충남 전북 전남 경북 경남 제주
수원 성남 고양 용인 부천 안산 안양 남양주 화성 평택 의정부 시흥 파주 김포 광명 군포 하남 오산 이천 안성
의왕 양주 포천 여주 동두천 과천 가평 양평 연천 춘천 원주 강릉 동해 태백 속초 삼척 홍천 횡성 영월 평창
정선 철원 화천 양구 인제 고성 양양 청주 충주 제천 보은 옥천 영동 증평 진천 괴산 음성 단양 천안 공주
보령 아산 서산 논산 계룡 당진 금산 부여 서천 청양 홍성 예산 태안 전주 군산 익산 정읍 남원 김제 완주
진안 무주 장수 임실 순창 고창 부안 목포 여수 순천 나주 광양 담양 곡성 구례 고흥 보성 화순 장흥 강진
해남 영암 무안 함평 영광 장성 완도 진도 신안 포항 경주 김천 안동 구미 영주 영천 상주 문경 경산 의성
청송 영양 영덕 청도 고령 성주 칠곡 예천 울진 울릉 창원 진주 통영 사천 김해 밀양 거제 양산 의령 함안
창녕 남해 하동 산청 함양 거창 합천 서귀포 강남 강북 강서 강동 종로 중구 마포 용산 송파 서초 해운대
일대 일원 전역 전국 각지 시내 곳곳 등 및 지역 도심""".split())


def vague_place(v):
    """True, если «место» — это только город/район/провинция («경북 포항», «포항시 일대»):
    по такому названию в навигаторе место проведения не найти."""
    words = re.findall(r"[가-힣A-Za-z0-9]+", v or "")
    if not words:
        return True
    for w in words:
        base = re.sub(r"(특별자치시|특별자치도|특별시|광역시|시|군|구|도|읍|면)$", "", w)
        if w not in CITIES_KO and base not in CITIES_KO and not re.fullmatch(SIDO, w):
            return False
    return True


def navigator_target(it, text, ai_venue, region_hint=None):
    """Возвращает (что_вставлять_в_навигатор, это_адрес?) или (None, False)."""
    place = it.get("place_ko")
    if place:                                     # выставочные центры: место из официального списка
        for pattern, addr in CENTER_ADDRESSES:
            if re.search(pattern, place):
                return addr, True
        addr = kakao_lookup(place, region_hint)
        return (addr, True) if addr else (place, False)
    venue = squash(ai_venue) if ai_venue and verbatim(ai_venue, text) else None
    if not venue or vague_place(venue):
        venue = venue_from_text(text)
    if venue and vague_place(venue):
        log(f"  место «{venue}» — это только город/район, точной площадки нет")
        return None, False
    addr = find_address(text, venue) or kakao_lookup(venue, region_hint)
    if addr:
        return addr, True
    if venue:
        return venue, False
    return None, False


SEPARATOR = "➖➖➖➖➖➖➖➖➖➖"   # черта «пост закончился»


def navigator_message(target, is_address, last=True):
    """Отдельное сообщение — ТОЛЬКО адрес (или название места), чтобы скопировать его целиком.
    После последнего адреса — разделительная черта (она не копируется вместе с адресом)."""
    msg = f"<code>{html.escape(target)}</code>"
    return msg + "\n\n" + SEPARATOR if last else msg


def navigator_hint(is_address):
    """Пояснение для основного поста."""
    if is_address:
        return "🧭 Адрес для навигатора — в следующем сообщении 👇 (нажмите, чтобы скопировать)"
    return ("🧭 Точного адреса в афише нет — в следующем сообщении название места 👇 "
            "(нажмите, чтобы скопировать, и найдите в Naver/Kakao Map)")


# ---------- ИИ ----------
_bad_models = set()
_search_ok = USE_GOOGLE_SEARCH
_models = None
_ST = {"ai_exhausted": {}}   # заменяется состоянием из seen.json в main()
MAX_MODELS = 20
_SKIP_MODEL = re.compile(r"image|tts|audio|live|embed|vision|robotics|computer|nano|omni|"
                         r"learnlm|aqa|thinking|-pro|banana|veo|imagen|transcribe", re.I)


def pt_day():
    """Дневные лимиты Gemini обнуляются в полночь по тихоокеанскому времени (17:00 по Корее)."""
    return (datetime.now(timezone.utc) - timedelta(hours=8)).strftime("%Y-%m-%d")


def model_list():
    """Модели, доступные этому ключу: сначала из GEMINI_MODELS, потом остальные Flash, Flash-Lite
    и крупные Gemma. У каждой модели свой бесплатный дневной лимит — так их хватает надолго."""
    global _models
    if _models is not None:
        return _models
    preferred = [m.strip() for m in GEMINI_MODELS.split(",") if m.strip()]
    found = []
    try:
        res = json.loads(get_text("https://generativelanguage.googleapis.com/v1beta/models"
                                  f"?pageSize=1000&key={GEMINI_API_KEY}", timeout=20))
        for m in res.get("models", []):
            name = m.get("name", "").replace("models/", "")
            if ("generateContent" in m.get("supportedGenerationMethods", [])
                    and re.match(r"(gemini|gemma)-", name) and not _SKIP_MODEL.search(name)):
                found.append(name)
    except Exception as e:
        log("  список моделей не получен:", str(e)[:150])

    def rank(n):
        size = re.search(r"-(\d+)b", n)
        if n.startswith("gemma"):
            return (2, -(int(size.group(1)) if size else 0), n)
        return (1 if "lite" in n else 0, 0, "".join(chr(255 - ord(c)) for c in n))  # новее — раньше

    gemma_ok = [n for n in found if not n.startswith("gemma")
                or (re.search(r"-(\d+)b", n) and int(re.search(r"-(\d+)b", n).group(1)) >= 12)]
    others = sorted((n for n in gemma_ok if n not in preferred), key=rank)
    _models = ([m for m in preferred if not found or m in found] + others)[:MAX_MODELS] or preferred
    log("  модели ИИ:", ", ".join(_models))
    return _models


def gemini(prompt, search=False):
    """Возвращает (текст ответа, [ссылки-источники из поиска Google])."""
    global _search_ok
    if not GEMINI_API_KEY:
        raise RuntimeError("не указан GEMINI_API_KEY")
    errors = []
    exhausted = _ST.setdefault("ai_exhausted", {})
    for model in model_list():
        if model in _bad_models or exhausted.get(model) == pt_day():
            continue
        is_gemma = model.startswith("gemma")      # Gemma: без поиска и без JSON-режима
        use_search = search and _search_ok and not is_gemma
        payload = {"contents": [{"parts": [{"text": prompt}]}],
                   "generationConfig": {"temperature": 0.4}}
        if use_search:
            payload["tools"] = [{"google_search": {}}]
        elif not is_gemma:
            payload["generationConfig"]["responseMimeType"] = "application/json"
        url = (f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
               f"?key={GEMINI_API_KEY}")
        search_dropped = False
        for attempt in (1, 2):
            try:
                res = post_json(url, payload, timeout=GEMINI_TIMEOUT)
                cand = res["candidates"][0]
                text = "".join(p.get("text", "") for p in cand["content"]["parts"])
                sources = [c["web"]["uri"] for c in
                           cand.get("groundingMetadata", {}).get("groundingChunks", []) if "web" in c]
                log(f"  ИИ: {model}" + (" + поиск Google" if use_search else ""))
                if search_dropped:
                    _search_ok = False           # лимит поиска кончился — до конца запуска без него
                return text, sources
            except urllib.error.HTTPError as e:
                full = e.read().decode(errors="ignore")
                msg = full[:300]
                if e.code == 429:
                    quotas = re.findall(r'"quotaId":\s*"([^"]+)"(?:[^}]*?"quotaValue":\s*"(\d+)")?', full)
                    msg = "лимит: " + (", ".join(f"{q}={v or '?'}" for q, v in quotas) or msg[:200])
                    if use_search and attempt == 1:
                        # возможно, кончился лимит именно на поиск Google — пробуем ту же модель без поиска
                        log(f"  {model} с поиском: {msg[:200]} — повтор без поиска")
                        use_search = False
                        search_dropped = True
                        payload.pop("tools", None)
                        payload["generationConfig"]["responseMimeType"] = "application/json"
                        continue
                    if "PerDay" in full:
                        exhausted[model] = pt_day()  # дневной лимит кончился — до 17:00 KST не трогаем
                if use_search and e.code in (400, 403) and attempt == 1:
                    log(f"  поиск Google в Gemini недоступен (HTTP {e.code}) — продолжаю без него")
                    _search_ok = use_search = False
                    payload.pop("tools", None)
                    payload["generationConfig"]["responseMimeType"] = "application/json"
                    continue
                if e.code >= 500 and attempt == 1:
                    log(f"  {model}: перегружен, повтор через 10 сек")
                    time.sleep(10)
                    continue
                errors.append(f"{model}: HTTP {e.code} {msg}")
                if e.code in (429, 404) or e.code >= 500:
                    _bad_models.add(model)
                    break
                raise RuntimeError(errors[-1])
            except Exception as e:
                errors.append(f"{model}: {e}")
                _bad_models.add(model)
                break
        log(f"  {errors[-1][:160] if errors else model} — следующая модель")
    raise RuntimeError("; ".join(errors) or "Gemini недоступен")


def resolve(url):
    try:
        _, _, final = http(url, timeout=15, max_bytes=1)
        return final
    except Exception:
        return None


STYLE = """Ты — главный редактор русскоязычного Telegram-канала «К-Афиша | События в Корее».
Ты билингв: корейский и русский для тебя оба родные. Читатели — русскоязычные, живущие в Корее
или едущие туда. Канал публикует ТОЛЬКО афиши мероприятий, которые можно посетить.

ПУБЛИКУЕМ: концерты и выступления любых артистов в Корее (K-pop, рок, джаз, классика, оркестры,
филармонии, диджеи, стендап, мюзиклы, балет, шоу, фанмитинги в Корее), фестивали, выставки
(авто, мото, авиа, технологии, мода, бьюти, искусство, еда, игры и т.д.), авиашоу, ярмарки и
маркеты, мастер-классы и тренинги для публики, массовые городские события (бесплатные тоже),
открытие новых мест досуга, сезонные места отдыха (горнолыжные курорты, катки, аквапарки,
пляжи, фестивали цветения/огней) — с датами открытия, ценами и акциями.
НЕ ПУБЛИКУЕМ (верни "skip": true): релизы треков и альбомов, коллаборации, камбэки, чарты,
новости о звёздах, рецензии, политику, экономику, происшествия, B2B-конференции, семинары,
профессиональные форумы, события за пределами Кореи, уже прошедшие события.

ФИЛЬТР ИЗВЕСТНОСТИ (только для певцов, певиц, групп, рэперов, диджеев и музыкантов НЕклассических
жанров — K-pop, поп, рок, инди, хип-хоп, R&B, трот, баллады, джаз, электроника): публикуем, ТОЛЬКО
если артист известен за пределами Кореи — мировые звёзды, иностранные артисты с мировым именем,
K-pop группы и солисты с международным фандомом (мировые туры, выступления за рубежом, мировые
чарты, известность в России/СНГ). Если артист популярен только внутри Кореи (местные трот-, балладные,
инди-исполнители, локальные группы, малоизвестные новички) или ты не уверен, что он известен за
рубежом — "skip": true, reason «известен только в Корее». Классическая музыка, оркестры, оперы,
балет, мюзиклы, выставки, фестивали, шоу, сезонные места и прочие НЕконцертные события этот
фильтр НЕ касается. Трот-исполнители (в т.ч. из шоу Mister Trot, Miss Trot и т.п.), их концерты и
фанмитинги — почти всегда только корейская известность: "skip". Сборные фестивали публикуем, если в составе есть хотя бы один артист с
международной известностью.

ОБЯЗАТЕЛЬНО в посте (если чего-то из обязательного нет в материалах — "skip": true):
- 📅 дата(ы) проведения и 🕐 время начала. Для многодневных выставок/фестивалей/сезонных мест —
  даты и часы работы; если часов нет в материалах, напиши «🕐 часы работы — на официальном сайте».
  Для концертов и шоу время начала обязательно.
- 📍 место: площадка и город.
- 🔗 ссылка на официальную покупку билетов/бронирование — выбирай ТОЛЬКО из списка «Ссылки»
  (поле link_index). Если ни одна не подходит — "skip": true.
Если есть в материалах: 💰 цены (в вонах, при желании ~в долларах), 🎟 дата и время открытия
продаж (и предпродажи), акции и скидки, возраст.

Стиль: не переводи дословно — перескажи так, как написал бы русский журналист с нуля. Коротко,
живо, без канцелярита. Корейские имена — по Концевичу, устоявшиеся формы как в русских СМИ
(Сеул, Пусан, Самсунг). Названия K-pop групп — как пишут фанаты (BTS, THE BOYZ), при первом
упоминании можно оригинал в скобках. Корейские реалии кратко поясняй.
Иностранные имена и названия, записанные по-корейски, возвращай к их настоящей форме, а не
транслитерируй корейское написание: 리즈 콩쿠르 — конкурс пианистов в Лидсе, 베를린 필하모닉 —
Берлинский филармонический оркестр, 차이콥스키 — Чайковский.
ВАЖНО: многие мюзиклы, спектакли и шоу в Корее — иностранные или о реальных иностранцах. В корейском
нет звуков «т» в «th», «ф», «в», «з», поэтому побуквенная передача корейского даёт ошибки
(아가사 → «Агаса» — НЕПРАВИЛЬНО, это Агата Кристи, Agatha). Порядок: 1) если в афише есть латинское
написание (〈아가사 AGATHA〉) — переводи с него; 2) если имя или название похоже на иностранное —
определи оригинал и пиши принятую русскую форму: 아가사 — Агата, 마틸다 — «Матильда»,
지킬 앤 하이드 — «Джекилл и Хайд», 오페라의 유령 — «Призрак Оперы», 레미제라블 — «Отверженные»,
엘리자벳 — «Элизабет», 프랑켄슈타인 — «Франкенштейн», 모차르트 — Моцарт, 반 고흐 — Ван Гог,
셰익스피어 — Шекспир, 앨런 튜링 — Алан Тьюринг; 3) корейскую транслитерацию по Концевичу применяй
ТОЛЬКО к корейским именам и словам.
Название события (концерта, тура, выставки) переводи на русский и СРАЗУ дублируй оригиналом
в скобках, как в афише: «Снова, сегодня» (다시, 오늘); «Новогодний концерт-кроссовер»
(서초문화원 송년음악회 [크로스오버 콘서트]).
Если выступает артист или группа — 1–2 предложения о них: кто это, жанр, чем известны. Бери из
материалов; об известных артистах можно общеизвестное, но без цифр, дат и имён, в которых не уверен.
Структура: 1) <b>Заголовок</b> с одним эмодзи; 2) кто выступает / что за событие и почему стоит
сходить (2–4 коротких предложения); 3) блок фактов строками 📅 🕐 📍 💰 🎟 (только то, что
известно; 🕐 — только время начала, продолжительность пиши строкой ⏱). В строке 📍 — место по-русски и в скобках корейское название как в афише. Адрес НЕ пиши —
бот отправит его отдельным сообщением;
4) последней строкой 3–6 хэштегов: город (#Сеул #Пусан #Инчхон #Тэгу #Тэджон #Кванджу #Ульсан
#Сувон #Гоян #Сонам #Чеджу …), провинция (#Кёнгидо #Канвондо #Чхунчхон #Кёнсан #Чолла #ЧеджуДо) —
провинцию ставь ТОЛЬКО если город в ней находится; Сеул, Пусан, Инчхон, Тэгу, Тэджон, Кванджу, Ульсан —
отдельные города, провинцию для них НЕ ставь (Гоян, Сувон, Сонам — это #Кёнгидо),
категория (#концерт #kpop #фанмитинг #мюзикл #классика #диджей #выставка #автошоу #мотошоу
#авиашоу #технологии #мода #бьюти #мастеркласс #фестиваль #маркет #бесплатно #горнолыжка
#аквапарк #сезонное #новоеместо и т.п.). Хэштеги без пробелов и дефисов.
Разметка: только <b> и <i>; перенос строки — обычный перевод строки, НЕ <br>. Длина поста без хэштегов — до 750 символов. Ссылку в текст
НЕ вставляй, её добавит бот.
Не выдумывай ничего, чего нет в материалах (и в результатах поиска, если он есть).
ЯЗЫК: весь пост — на грамотном русском языке без орфографических ошибок (в Корею, Сеул, мюзикл).
Корейские буквы допустимы ТОЛЬКО в скобках с оригиналом названия события и места. Всё остальное
переводи: даты — «21 января 2027», а не «2027년 1월 21일» или «2027.01.21»; время — «19:30»,
«평일» — будни, «주말» — выходные; цены — «132 000 вон», категории мест — «VIP», «R», «S»,
«стоячий партер» (не «스탠딩석»); продолжительность — «170 минут». Имена иностранных артистов —
по-русски, как в русских СМИ (Хейли Уильямс), никогда не смешивай русские и корейские буквы в
одном слове. День недели не пиши (его легко перепутать). Хэштег #kpop — только для корейских
поп-артистов; для иностранцев — #рок, #поп и т.п.

Популярность ("priority"): "hot" — большой концерт/звезда (K-pop группы, мировые артисты,
крупные площадки KSPO DOME, Гочхок, Чамсиль, Inspire Arena), билеты разлетятся быстро, крупное
авто/авиашоу, громкое открытие; иначе "normal".
"""

ANSWER_FORMAT = ('Ответь строго одним JSON-объектом без пояснений: {"skip": true/false, '
                 '"reason": "кратко почему skip", "priority": "hot" или "normal", '
                 '"event_key": "латиницей: название-город-ГГГГММДД первой даты", '
                 '"start_date": "ГГГГ-ММ-ДД — ПЕРВЫЙ день проведения, иначе пусто", '
                 '"sale_open": "ГГГГ-ММ-ДДTЧЧ:ММ — дата и время (по Корее) открытия ОБЩЕЙ продажи билетов, '
                 'только если они точно указаны в материалах; иначе пусто", '
                 '"end_date": "ГГГГ-ММ-ДД — ПОСЛЕДНИЙ день проведения (для однодневного — его дата; '
                 'для сезонного места — последний день сезона, если известен), иначе пусто", '
                 '"link_index": номер ссылки из списка, "post": "текст поста", '
                 '"venue_ko": "КОНКРЕТНАЯ площадка на корейском ДОСЛОВНО как в материалах (зал, парк, пляж, '
                 'стадион — скопируй, не переводи и не дополняй); если в материалах указан только город или '
                 'район без конкретного места — пустая строка", '
                 '"city_ru": "город по-русски, если он точно известен из материалов (Сеул, Пусан, Гоян…), иначе пусто"}')


def parse_json(text):
    text = re.sub(r"^```(?:json)?|```$", "", text.strip()).strip()
    return json.loads(text[text.find("{"): text.rfind("}") + 1], strict=False)


def make_post(it, text, links):
    today = now_kst()
    use_search = USE_GOOGLE_SEARCH and (it["kind"] in ("news", "seasonal") or not text.strip())
    link_list = "\n".join(f"{i}. {u}" for i, u in enumerate(links)) or "(нет)"
    prompt = (f"{STYLE}\nСегодня {today:%Y-%m-%d} (KST).\n"
              + ("Используй поиск Google, чтобы проверить дату, время, место, цены, акции и найти "
                 "официальную страницу покупки билетов/бронирования. Найденные официальные ссылки "
                 "можешь указать в поле \"extra_links\": [\"https://...\"].\n" if use_search else "")
              + f"\nИсточник: {it['source']}\nЗаголовок: {it['title']}\n"
              + f"Ссылки:\n{link_list}\n\nМатериал:\n{text[:6500] or '(текста нет — только заголовок)'}\n\n"
              + recent_block(_ST)
              + (f"Похоже на гастроли уже опубликованного события «{it['tour_of'].get('t', '')}» "
                 f"({it['tour_of'].get('v', '')}, {it['tour_of'].get('s', '')}). Если это ТОТ ЖЕ спектакль "
                 "или концерт (тот же артист/труппа/постановка) в другом городе или зале, НЕ ставь skip "
                 "из-за этого, а добавь в JSON поле \"same_tour\": true; если это другое событие с похожим "
                 "названием — \"same_tour\": false.\n\n" if it.get("tour_of") else "")
              + ANSWER_FORMAT)
    out, sources = gemini(prompt, search=use_search)
    data = parse_json(out)
    # ссылки, найденные поиском: берём только реальные адреса доверенных/официальных доменов
    extra = [u for u in data.get("extra_links", []) if isinstance(u, str)]
    for s in sources[:6]:
        r = resolve(s)
        if r:
            extra.append(r)
    return data, extra


def link_ok(u, it=None):
    """Официальная ссылка на конкретное событие: не СМИ/блог/соцсеть и не просто главная страница."""
    p = urllib.parse.urlparse(u or "")
    dom = p.netloc.lower()
    if not dom or p.scheme not in ("http", "https"):
        return False
    if not p.path.strip("/") and not p.query and not p.fragment:
        return False                     # главная страница сайта — не ссылка на событие
    if any(dom.endswith(d) for d in TRUSTED_LINK_DOMAINS):
        return True
    if re.search(NOT_OFFICIAL, dom) or re.search(r"articleView|/news/|/article", u, re.I):
        return False
    art = urllib.parse.urlparse((it or {}).get("article_url", "")).netloc.lower()
    return not (art and dom == art)       # сама новостная статья — не официальная ссылка


# ---------- защита от повторов ----------
def recent_block(st):
    """Список недавно опубликованных событий — чтобы ИИ узнал то же событие с другого сайта."""
    rec = st.get("recent", [])[-40:]
    if not rec:
        return ""
    lines = "\n".join(f"- {r.get('t', '')} | {r.get('v', '')} | {r.get('s', '')}" for r in rec)
    return ("Уже опубликованные события (название | место | первая дата). Если этот материал — о ТОМ ЖЕ "
            "событии (тот же артист/спектакль, то же место и даты, даже если название написано иначе или "
            "источник другой), верни \"skip\": true, reason «дубль».\n" + lines + "\n\n")


def event_sig(venue, start):
    v, s = squash(str(venue or "")), str(start or "").strip()
    if len(v) < 2 or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", s):
        return ""
    return f"{v}|{s}"


def is_duplicate(st, sig):
    return bool(sig) and any(r.get("sig") == sig for r in st.get("recent", []))


def bootstrap_recent(st):
    """Первый запуск после обновления: берём уже опубликованные посты из st["posted"]."""
    if st.get("recent") or not st.get("posted"):
        return
    rec = []
    for p in st["posted"].values():
        lines = strip_tags(p.get("text", "")).splitlines()
        title = next((l.strip() for l in lines if l.strip()), "")
        place = next((l.strip() for l in lines if l.strip().startswith("📍")), "")
        ko = re.findall(r"\(([^()]*[가-힣][^()]*)\)", place)
        rec.append({"t": title[:80], "v": ko[-1] if ko else place.lstrip("📍 ")[:60], "s": "", "sig": "",
                    "at": now_kst().isoformat()})
    st["recent"] = rec


def remember_event(st, title, venue, start, sig, mid=None, end="", sale="", city="", tk=""):
    rec = st.setdefault("recent", [])
    rec.append({"t": title[:80], "v": str(venue or "")[:60], "s": str(start or ""), "sig": sig,
                "at": now_kst().isoformat(), "mid": mid, "e": end, "sale": sale, "city": city, "tk": tk})
    del rec[:-300]


# ---------- гастроли: один спектакль/артист в разных городах — один пост ----------
TOUR_MERGE = True            # новые города гастролей дописывать в уже опубликованный пост
TOUR_DAYS = 120              # искать первый пост гастролей среди опубликованных за столько дней
_TOUR_STOP = {"tour", "투어", "전국투어", "in", "앵콜", "encore", "seoul", "busan", "daegu", "incheon", "gwangju",
              "daejeon", "ulsan", "sejong", "suwon", "goyang", "ilsan", "seongnam", "changwon", "cheongju",
              "jeonju", "cheonan", "pohang", "gimhae", "jeju", "gangneung", "chuncheon", "wonju", "gyeongju",
              "andong", "yeosu", "suncheon", "mokpo", "gumi", "jinju", "anyang", "ansan", "bucheon", "yongin"}


def tour_key(title):
    """Название без города и чисел: «2026 크리스마스 특별공연 [대학로 로코 연극 어바웃타임] – 울산» →
    «크리스마스특별공연대학로로코연극어바웃타임». Пустая строка, если название слишком общее."""
    words = re.findall(r"[가-힣]+|[A-Za-z]+", strip_tags(title or ""))
    keep = []
    for w in words:
        lw = w.lower()
        if lw in _TOUR_STOP:
            continue
        base = re.sub(r"(?:시|공연|편|투어)$", "", w)
        if w in CITIES_KO or (base != w and base in CITIES_KO):
            continue
        keep.append(lw)
    key = "".join(keep)
    return key if len(key) >= 6 else ""


def find_tour(st, it):
    """Уже опубликованный (и ещё не завершившийся) пост тех же гастролей, если есть."""
    tk = tour_key(it.get("title", ""))
    if not TOUR_MERGE or not tk:
        return None
    cutoff = now_kst() - timedelta(days=TOUR_DAYS)
    for rec in reversed(st.get("recent", [])):
        if not rec.get("mid") or str(rec["mid"]) not in st.get("posted", {}):
            continue
        if "tk" not in rec:      # посты до 26.11.2026: берём корейский оригинал из первой строки поста
            first = next((l for l in strip_tags(st["posted"][str(rec["mid"])].get("text", "")).splitlines()
                          if l.strip()), "")
            ko = re.findall(r"\(([^()]*[가-힣][^()]*)\)", first)
            rec["tk"] = tour_key(ko[-1]) if ko else ""
        if rec["tk"] != tk:
            continue
        at = parse_dt(rec.get("at", ""))
        if at and at.replace(tzinfo=None) >= cutoff.replace(tzinfo=None):
            return rec
    return None


def day_range(start, end):
    s, e = _d(start), _d(end)
    if s and e and e > s:
        if (s.year, s.month) == (e.year, e.month):
            return f"{s.day}–{e.day} {MONTHS[e.month]}"
        return f"{s.day} {MONTHS[s.month]} – {e.day} {MONTHS[e.month]}"
    x = s or e
    return f"{x.day} {MONTHS[x.month]}" if x else ""


TOUR_HEAD = "🗺 <b>Гастроли — также в других городах:</b>"


def tour_text(base, lines, extra_tags):
    """Текст поста + блок городов гастролей перед строкой хэштегов (и черты, если она в посте)."""
    body, tail = base.rstrip(), []
    while True:
        head, _, last = body.rpartition("\n")
        if last.strip() == SEPARATOR or (last.strip().startswith("#")
                                         and not any(t.startswith("#") for t in tail)):
            tail.insert(0, last.strip())
            body = head.rstrip()
            continue
        break
    tags = [t for t in tail if t.startswith("#")]
    if tags:
        have = set(tags[0].split())
        tags[0] = " ".join(tags[0].split() + [t for t in extra_tags if t not in have])
        tail = [tags[0] if t.startswith("#") else t for t in tail]
    elif extra_tags:
        tail.insert(0, " ".join(extra_tags))
    return body + "\n\n" + TOUR_HEAD + "\n" + "\n".join(lines) + "".join("\n\n" + t for t in tail)


def tg_len(text):
    """Длина так, как её считает Telegram: без HTML-разметки, в единицах UTF-16 (эмодзи = 2)."""
    return len(html.unescape(re.sub(r"<[^>]+>", "", text)).encode("utf-16-le")) // 2


def merge_tour(st, rec, data, link, target):
    """Дописывает новый город гастролей в уже опубликованный пост. True — получилось."""
    mid = str(rec["mid"])
    p = st["posted"].get(mid)
    if not p:
        return False
    city = str(data.get("city_ru", "")).strip()
    when = day_range(data.get("start_date"), data.get("end_date"))
    if not city or not when:
        return False
    a = f'<a href="{html.escape(link, quote=True)}">билеты</a>'
    full = f"📍 {html.escape(city)}, {when}: {html.escape(target)} · {a}"
    short = f"📍 {html.escape(city)}, {when} · {a}"
    base = p.get("base") or p["text"]
    lines = list(p.get("tour", []))
    tag = "#" + re.sub(r"[\s\-]+", "", city)
    tags = list(p.get("tour_tags", [])) + ([tag] if tag not in p.get("tour_tags", []) else [])
    limit = (1024 if p.get("caption") else 4096) - 40   # запас под пометку «завершилось»
    new_text = None
    for line in (full, short):
        cand = tour_text(base, lines + [line], tags)
        if tg_len(cand) <= limit:
            new_text, lines = cand, lines + [line]
            break
    if new_text is None:
        return False
    if p.get("caption"):
        tg("editMessageCaption", {"chat_id": CHANNEL, "message_id": mid, "caption": new_text,
                                  "parse_mode": "HTML"})
    else:
        tg("editMessageText", {"chat_id": CHANNEL, "message_id": mid, "text": new_text,
                               "parse_mode": "HTML", "disable_web_page_preview": "true"})
    add_share_button(int(mid), new_text)      # правка подписи убирает кнопку — возвращаем
    end = str(data.get("end_date") or data.get("start_date") or "").strip()
    p.update({"base": base, "tour": lines, "tour_tags": tags, "text": new_text})
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", end) and end > p.get("end", ""):
        p["end"] = end                        # «завершилось» — после последнего города
        rec["e"] = end
    try:
        events = site_load()
        for ev in events:
            if str(ev.get("mid")) == mid:
                ev["text"] = new_text
                if re.fullmatch(r"\d{4}-\d{2}-\d{2}", end) and end > str(ev.get("end", "")):
                    ev["end"] = end
        site_save(events)
    except Exception as e:
        log("  сайт: гастроли не сохранены:", str(e)[:200])
    return True


# ---------- корректура ----------
PROOF = """Ты — корректор русскоязычного Telegram-канала об афишах в Корее. Ниже готовый пост.
Исправь в нём:
- орфографию, грамматику, пунктуацию и опечатки («в Корию» → «в Корею», «мьюзикл» → «мюзикл»);
- иностранные имена и названия, ошибочно переданные с корейского («конкурс имени Риза» → «конкурс
  пианистов в Лидсе», «Агаса» → «Агата» (Агата Кристи, 아가사 AGATHA), «Матилда» → «Матильда»),
  — запиши в принятой русской форме. Сверяйся с оригиналом в скобках: если там есть латиница
  или узнаваемое иностранное имя, русское название должно ему соответствовать (Agatha — Агата,
  а не Агаса; Turing — Тьюринг, а не Тюринг);
- корейские слова и фрагменты в русском тексте — переведи на русский. Корейский оригинал оставь
  ТОЛЬКО в скобках после названия события и названия места. Даты — «21 января 2027», время — «19:30»,
  «평일» — будни, «주말» — выходные, цены — «132 000 вон», «스탠딩석» — стоячий партер, «지정석» —
  места с нумерацией, «석» после VIP/R/S убери, «분» — минут, «인터미션 포함» — с антрактом;
- слова, где смешаны русские и корейские буквы («헤일리 윌리엄с»), — напиши по-русски («Хейли Уильямс»);
- корейские названия, ошибочно переданные по-русски («сефонский центр»), — исправь («Сечжонский центр»).
Ничего не добавляй и не выдумывай. Не меняй факты, цифры, эмодзи, порядок строк, разметку <b> и <i>
и строку хэштегов (кроме явных ошибок в ней). Если ошибок нет — верни текст без изменений.
Ответь строго одним JSON-объектом: {"post": "исправленный текст"}

Пост:
"""


def proofread(post):
    try:
        out, _ = gemini(PROOF + post)
        fixed = str(parse_json(out).get("post", "")).strip()
    except Exception as e:
        log("  корректура не удалась:", str(e)[:150])
        return post
    if (not fixed or not (0.75 * len(post) <= len(fixed) <= 1.3 * len(post))
            or ("#" in post and "#" not in fixed)):
        log("  корректура отброшена (подозрительный результат)")
        return post
    if fixed != post:
        log("  корректура: текст исправлен")
    return fixed


# ---------- Telegram ----------
ALLOWED_TAG = re.compile(r"</?(b|i)>|<a href=\"[^\"<>]+\">|</a>")


def sanitize(text):
    """Переносы <br> → новая строка; прочие HTML-теги убираем; остальное экранируем."""
    text = re.sub(r"(?i)<br\s*/?>", "\n", text)
    text = re.sub(r"(?i)</?p\s*>", "\n", text)
    text = re.sub(r"</?(?!(?:b|i)>)(?!a\s+href=)(?!/a>)[a-zA-Z][^>]*>", "", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    out, pos = [], 0
    for m in ALLOWED_TAG.finditer(text):
        out.append(html.escape(html.unescape(text[pos:m.start()]), quote=False))
        out.append(m.group(0))
        pos = m.end()
    out.append(html.escape(html.unescape(text[pos:]), quote=False))
    return "".join(out)


def tg(method, fields, photo=None):
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/{method}"
    boundary = uuid.uuid4().hex
    body = b""
    for k, v in fields.items():
        body += (f"--{boundary}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n"
                 f"{v}\r\n").encode()
    if photo:
        body += (f"--{boundary}\r\nContent-Disposition: form-data; name=\"photo\"; "
                 f"filename=\"image.jpg\"\r\nContent-Type: image/jpeg\r\n\r\n").encode()
        body += photo + b"\r\n"
    body += f"--{boundary}--\r\n".encode()
    req = urllib.request.Request(url, data=body, headers={
        "Content-Type": f"multipart/form-data; boundary={boundary}"})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            res = json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        res = json.loads(e.read().decode() or "{}")
    if not res.get("ok"):
        raise RuntimeError(res)
    result = res.get("result")
    return result.get("message_id") if isinstance(result, dict) else result


def publish(text, photo, nav=None):
    """Пост (с официальной афишей, если есть) + отдельное сообщение с адресом для навигатора.
    Возвращает (номер сообщения с текстом, это подпись к фото?, итоговый текст)."""
    mid = None
    is_caption = False
    if not nav and nav is not False:
        text = text + "\n\n" + SEPARATOR   # адреса нет — черта в конце самого поста
    # запас 40 символов — чтобы потом влезла пометка «Мероприятие завершилось» (лимит подписи 1024)
    if photo:
        # без афиши пост не публикуем: если Telegram не принял картинку (например IMAGE_PROCESS_FAILED),
        # пробуем ещё раз, а потом отменяем весь пост — текст без афиши не отправляется
        with_caption = len(text) <= 1024 - 40
        fields = {"chat_id": CHANNEL}
        if with_caption:
            fields.update({"caption": text, "parse_mode": "HTML"})
        err = None
        for attempt in range(2):
            try:
                pid = tg("sendPhoto", fields, photo)
                err = None
                break
            except Exception as e:
                err = e
                log("  афиша не ушла:", str(e)[:200])
                if attempt == 0:
                    time.sleep(5)
        if err is not None:
            raise RuntimeError("Telegram не принял афишу — пост не опубликован")
        if with_caption:
            mid, is_caption = pid, True
    if mid is None:
        mid = tg("sendMessage", {"chat_id": CHANNEL, "text": text, "parse_mode": "HTML",
                                 "disable_web_page_preview": "true"})
    add_share_button(mid, text)
    if nav:
        tg("sendMessage", {"chat_id": CHANNEL, "text": nav, "parse_mode": "HTML"})
    return mid, is_caption, text


SHARE_BUTTON = True    # кнопка «Поделиться с другом» под постом (при пометке «завершилось» она пропадает)


def add_share_button(mid, text):
    """Кнопка под постом: открывает выбор чата в Telegram с готовой ссылкой на этот пост."""
    if not SHARE_BUTTON or not mid:
        return
    title = short_title(next((l for l in strip_tags(text).splitlines() if l.strip()), ""))
    share = ("https://t.me/share/url?url=" + urllib.parse.quote(post_link(mid), safe="")
             + "&text=" + urllib.parse.quote(f"{title} — событие в Корее, смотри!", safe=""))
    try:
        tg("editMessageReplyMarkup", {"chat_id": CHANNEL, "message_id": mid, "reply_markup": json.dumps(
            {"inline_keyboard": [[{"text": "📤 Поделиться с другом", "url": share}]]}, ensure_ascii=False)})
    except Exception as e:
        log("  кнопка «Поделиться» не добавлена:", str(e)[:200])


MONTHS = ["", "января", "февраля", "марта", "апреля", "мая", "июня", "июля", "августа",
          "сентября", "октября", "ноября", "декабря"]


def short_title(t):
    """Короткое русское название: без эмодзи в начале и без оригинала в скобках."""
    t = re.sub(r"^[^\wА-Яа-яЁё«\"]+", "", t or "").strip()
    t = re.split(r"\s+\(", t)[0].strip()
    return (t[:77] + "…") if len(t) > 80 else t


def parse_dt(s):
    try:
        d = datetime.fromisoformat(str(s).strip()[:16])
    except (TypeError, ValueError):
        return None
    return d.replace(tzinfo=KST) if d.tzinfo is None else d


def post_link(mid):
    return f"https://t.me/{CHANNEL.lstrip('@')}/{mid}"


def send_poll(post):
    """Опрос «Пойдёте?» под крупным концертом, затем черта-разделитель."""
    title = short_title(next((l for l in strip_tags(post).splitlines() if l.strip()), ""))
    try:
        tg("sendPoll", {"chat_id": CHANNEL, "question": f"Пойдёте? {title}"[:300],
                        "options": json.dumps([{"text": "Да, билет уже есть 🎟"},
                                               {"text": "Хочу, буду брать билеты 🔥"},
                                               {"text": "Подумаю 🤔"},
                                               {"text": "Не в этот раз"}], ensure_ascii=False),
                        "is_anonymous": "true"})
    except Exception as e:
        log("  опрос не отправлен:", str(e)[:200])
    try:
        tg("sendMessage", {"chat_id": CHANNEL, "text": SEPARATOR})
    except Exception as e:
        log("  черта не отправлена:", str(e)[:200])


def remind_sales(st):
    """Рубрика «Продажа билетов открывается»: напоминание ответом на пост за сутки до продаж
    (если пост вышел позже — за 2 часа)."""
    now = now_kst()
    for r in st.get("recent", []):
        if not r.get("mid") or not r.get("sale") or r.get("reminded"):
            continue
        sale = parse_dt(r["sale"])
        if not sale or sale <= now:
            r["reminded"] = True
            continue
        posted_at = parse_dt(r.get("at", "")) or now
        when = sale - timedelta(hours=24)
        if posted_at > when - timedelta(hours=1):          # пост вышел меньше чем за сутки до продаж
            when = sale - timedelta(hours=2)
            if posted_at > when - timedelta(hours=1):
                r["reminded"] = True                        # продажи вот-вот — пост сам по себе свежий
                continue
        if now < when:
            continue
        if sale.date() == now.date():
            day = "Сегодня"
        elif sale.date() == (now + timedelta(days=1)).date():
            day = "Завтра"
        else:
            day = f"{sale.day} {MONTHS[sale.month]}"
        text = (f"⏰ <b>{day} в {sale:%H:%M} открывается продажа билетов</b>\n\n"
                f"{html.escape(short_title(r.get('t', '')))}\n\n"
                f"Подробности и ссылка на билеты — в посте выше 👆\n\n{SEPARATOR}")
        try:
            tg("sendMessage", {"chat_id": CHANNEL, "text": text, "parse_mode": "HTML",
                               "reply_parameters": json.dumps({"message_id": int(r["mid"]),
                                                               "allow_sending_without_reply": True})})
            log(f"Напоминание о продажах: {r.get('t', '')[:60]}")
        except Exception as e:
            log("Напоминание не отправлено:", str(e)[:200])
        r["reminded"] = True


def weekly_digest(st):
    """По понедельникам (после 10:00 KST) — «Куда сходить на этой неделе» со ссылками на посты."""
    now = now_kst()
    week = now.strftime("%G-W%V")
    if now.weekday() != 0 or now.hour < 10 or st.get("digest_last") == week:
        return
    today, last = now.date(), now.date() + timedelta(days=6)
    events, sales = [], []
    for r in st.get("recent", []):
        if not r.get("mid"):
            continue
        s = parse_dt(r.get("s", ""))
        e = parse_dt(r.get("e", "")) or s
        title = html.escape(short_title(r.get("t", "")))
        link = f"<a href=\"{post_link(r['mid'])}\">{title}</a>"
        city = f" ({html.escape(r['city'])})" if r.get("city") else ""
        if s and e and s.date() <= last and e.date() >= today:
            if s.date() < today:
                label = f"до {e.day} {MONTHS[e.month]}"
            elif e.date() > s.date():
                label = f"{s.day} {MONTHS[s.month]} – {e.day} {MONTHS[e.month]}"
            else:
                label = f"{s.day} {MONTHS[s.month]}"
            events.append((s.date(), f"• {label} — {link}{city}"))
        sale = parse_dt(r.get("sale", ""))
        if sale and now <= sale and sale.date() <= last:
            sales.append((sale, f"• {sale.day} {MONTHS[sale.month]} в {sale:%H:%M} — {link}"))
    st["digest_last"] = week
    if not events and not sales:
        log("Подборка недели: событий нет — пропуск")
        return
    text = (f"🗓 <b>Куда сходить на этой неделе</b>\n"
            f"{today.day} {MONTHS[today.month]} — {last.day} {MONTHS[last.month]}\n")
    if events:
        text += "\n" + "\n".join(l for _, l in sorted(events)[:30]) + "\n"
    if sales:
        text += "\n🎟 <b>Открытие продаж на этой неделе</b>\n" + "\n".join(l for _, l in sorted(sales)[:15]) + "\n"
    text += "\n📤 Перешлите подборку друзьям — им тоже пригодится!\n\n" + SEPARATOR
    if len(text) > 4000:
        text = text[:3900].rsplit("\n•", 1)[0] + "\n…\n\n" + SEPARATOR
    try:
        tg("sendMessage", {"chat_id": CHANNEL, "text": text, "parse_mode": "HTML",
                           "disable_web_page_preview": "true"})
        log(f"Подборка недели опубликована: событий {len(events)}, продаж {len(sales)}")
    except Exception as e:
        log("Подборка недели не отправлена:", str(e)[:200])


REPORT_WEEKDAY, REPORT_HOUR = 6, 20    # отчёт владельцу: воскресенье после 20:00 KST


def track_subscribers(st):
    """Раз в день записывает число подписчиков канала."""
    day = now_kst().date().isoformat()
    subs = st.setdefault("subs", {})
    if day in subs:
        return
    subs[day] = int(tg("getChatMemberCount", {"chat_id": CHANNEL}))
    for d in sorted(subs)[:-120]:
        subs.pop(d, None)
    log(f"Подписчиков в канале: {subs[day]}")


def owner_id():
    admins = tg("getChatAdministrators", {"chat_id": CHANNEL}) or []
    return next((a["user"]["id"] for a in admins if a.get("status") == "creator"), None)


def weekly_report(st, force=False):
    """Раз в неделю — короткий отчёт владельцу канала личным сообщением.
    Бот может написать человеку, только если тот хоть раз нажал «Start» в чате с ботом."""
    now = now_kst()
    week = now.strftime("%G-W%V")
    if not force and (now.weekday() != REPORT_WEEKDAY or now.hour < REPORT_HOUR
                      or st.get("report_last") == week):
        return
    if not force:
        st["report_last"] = week
    subs = st.get("subs", {})
    days = sorted(subs)
    if not days:
        return
    cur = subs[days[-1]]
    week_ago = (now - timedelta(days=7)).date().isoformat()
    base_day = max([d for d in days if d <= week_ago], default=days[0])
    diff = cur - subs[base_day]
    since = (now - timedelta(days=7)).isoformat()
    posts = [r for r in st.get("recent", []) if r.get("mid") and str(r.get("at", "")) >= since]
    cities = {}
    for r in posts:
        if r.get("city"):
            cities[r["city"]] = cities.get(r["city"], 0) + 1
    upcoming_sales = [r for r in st.get("recent", []) if (parse_dt(r.get("sale", "")) or now) > now]
    text = (f"📊 <b>Отчёт К-Афиши за неделю</b>\n\n"
            f"👥 Подписчиков: <b>{cur}</b> ({'+' if diff >= 0 else ''}{diff} с {base_day[8:10]}.{base_day[5:7]})\n"
            f"📝 Опубликовано событий: <b>{len(posts)}</b>\n")
    if cities:
        text += "🏙 По городам: " + ", ".join(f"{c} {n}" for c, n in
                                             sorted(cities.items(), key=lambda x: -x[1])) + "\n"
    text += f"🎟 Впереди открытий продаж: {len(upcoming_sales)}\n"
    if not posts:
        text += "\n⚠️ За неделю не было ни одного поста — стоит проверить бота.\n"
    uid = owner_id()
    if not uid:
        log("Отчёт: не нашёл владельца канала")
        return
    try:
        tg("sendMessage", {"chat_id": uid, "text": text, "parse_mode": "HTML"})
        log("Отчёт владельцу отправлен")
    except Exception as e:
        log("Отчёт не отправлен (владелец должен один раз нажать Start в чате с ботом):", str(e)[:150])


GUIDE_FILE = "guide.txt"


def post_guide(st):
    """Публикует (или обновляет) и закрепляет памятку из guide.txt."""
    with open(GUIDE_FILE, encoding="utf-8") as f:
        text = f.read().strip()
    mid = st.get("guide_mid")
    if mid:
        try:
            tg("editMessageText", {"chat_id": CHANNEL, "message_id": mid, "text": text,
                                   "parse_mode": "HTML", "disable_web_page_preview": "true"})
            log("Памятка обновлена")
            return
        except Exception as e:
            if "not modified" in str(e):
                log("Памятка не изменилась")
                return
            log("Памятку не удалось обновить, публикую заново:", str(e)[:200])
    mid = tg("sendMessage", {"chat_id": CHANNEL, "text": text, "parse_mode": "HTML",
                             "disable_web_page_preview": "true"})
    st["guide_mid"] = mid
    save_state(st)
    try:
        tg("pinChatMessage", {"chat_id": CHANNEL, "message_id": mid, "disable_notification": "true"})
        log("Памятка опубликована и закреплена")
    except Exception as e:
        log("Памятка опубликована, но не закреплена:", str(e)[:200])


def mark_finished(st):
    """Дописывает «❌ Мероприятие завершилось» в начало постов о прошедших событиях."""
    today = now_kst().date()
    for mid, p in list(st["posted"].items()):
        try:
            end = datetime.strptime(p["end"], "%Y-%m-%d").date()
        except (KeyError, ValueError):
            st["posted"].pop(mid, None)
            continue
        if today < end + timedelta(days=MARK_FINISHED_AFTER_DAYS):
            continue
        new_text = f"{FINISHED_MARK}\n\n{p['text']}"
        try:
            if p.get("caption"):
                tg("editMessageCaption", {"chat_id": CHANNEL, "message_id": mid,
                                          "caption": new_text, "parse_mode": "HTML"})
            else:
                tg("editMessageText", {"chat_id": CHANNEL, "message_id": mid, "text": new_text,
                                       "parse_mode": "HTML", "disable_web_page_preview": "true"})
            log(f"Пост {mid} помечен как завершившийся (событие закончилось {p['end']})")
        except Exception as e:
            log(f"Пост {mid} не удалось пометить:", str(e)[:200])
        st["posted"].pop(mid, None)       # пробуем один раз, чтобы не повторять ошибку каждый запуск


_last_gen = 0


def get_image(url, prompt):
    global _last_gen
    if url:
        try:
            raw, _, _ = http(url, timeout=25)
            if len(raw) > 3000:
                return raw
        except Exception:
            pass
    if not (GENERATE_IMAGES and prompt):
        return None
    wait = 50 - (time.time() - _last_gen)
    if wait > 0:
        time.sleep(wait)
    try:
        raw, _, _ = http("https://image.pollinations.ai/prompt/" + urllib.parse.quote(prompt[:300])
                         + "?width=768&height=512", timeout=90)
        return raw if len(raw) > 5000 else None
    except Exception as e:
        log("  картинку сгенерировать не удалось:", e)
        return None
    finally:
        _last_gen = time.time()


# ---------- состояние ----------
def load_state():
    st = {"done": {}, "events": {}, "seasonal_last": "", "posted": {}}
    if os.path.exists(STATE_FILE):
        with open(STATE_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            st.update(data)
    return st


def save_state(st):
    cutoff = (now_kst() - timedelta(days=120)).isoformat()
    st["done"] = {k: v for k, v in st["done"].items() if v >= cutoff}
    st["events"] = {k: v for k, v in st["events"].items() if v >= cutoff}
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(st, f, ensure_ascii=False)


def norm_title(t):
    t = re.sub(r"\d+\s*차|티켓\s*오픈\s*안내|티켓오픈안내|티켓\s*오픈|오픈\s*안내|선예매|일반예매|"
               r"단독판매|좋은좌석|\[.*?\]|\(.*?\)", "", t)
    return re.sub(r"[\W_]+", "", t).lower()[:40]


# ---------- основной проход ----------
DIAG_URLS = {"COEX": "https://www.coex.co.kr/event/full-schedules/",
             "BEXCO": "https://www.bexco.co.kr/kor/CMS/EventScheduleMgr/list.do?mCode=MN214",
             "KINTEX": "https://www.kintex.com/web/ko/event/list.do"}


def diagnose(name):
    """Если источник ничего не вернул — пишем в журнал, что пришло вместо страницы."""
    url = DIAG_URLS.get(name)
    if not url:
        return
    try:
        raw, cs, final = http(url, timeout=20)
        page = decode(raw, cs)
        title = re.search(r"(?is)<title>(.*?)</title>", page)
        sample = re.findall(r"<a\s[^>]{0,160}", page)
        sample = [a for a in sample if re.search(r"exhibitions/|event_seq|fnView", a)][:2]
        log(f"  диагностика {name}: {len(raw)} байт, адрес {final}, заголовок "
            f"«{strip_tags(title.group(1))[:60] if title else '-'}», ссылки: {sample}")
    except urllib.error.HTTPError as e:
        log(f"  диагностика {name}: HTTP {e.code}")
    except Exception as e:
        log(f"  диагностика {name}: {e}")


def collect(st):
    items = []
    for name, fn in SOURCES:
        try:
            got = fn()
            log(f"Источник {name}: {len(got)}")
            if not got and name != "Google News":
                diagnose(name)
            items += got
        except Exception as e:
            log(f"Источник {name} недоступен: {e}")
    today = now_kst()
    queue, seen_titles = [], set()
    for it in items:
        if it["key"] in st["done"]:
            continue
        nt = norm_title(it["title"])
        if not nt or nt in seen_titles or nt in st["events"]:
            continue
        if any(w.lower() in it["title"].lower() for w in TITLE_BLACKLIST):
            st["done"][it["key"]] = today.isoformat()
            continue
        if it["kind"] == "expo":
            if it["score"] < 0:
                st["done"][it["key"]] = today.isoformat()
                continue
            if it.get("start"):
                start = datetime.fromisoformat(it["start"])
                if start < today - timedelta(days=1):
                    st["done"][it["key"]] = today.isoformat()
                    continue
                if start > today + timedelta(days=EXPO_DAYS_AHEAD):
                    continue            # рано — опубликуем ближе к дате
        seen_titles.add(nt)
        it["norm"] = nt
        queue.append(it)
    queue.sort(key=lambda x: -x["score"])
    queue = merge_same_news(queue)
    log(f"В очереди на проверку: {len(queue)}")
    return queue


_QUOTE = "\"'‘’“”「」『』《》〈〉<>"
_QUOTED_RE = re.compile(f"[{_QUOTE}]([^{_QUOTE}]{{2,40}})[{_QUOTE}]")


def _letters(t):
    return re.sub(r"[\W\d_]+", "", t).lower()


def merge_same_news(queue):
    """Несколько СМИ пишут об одном событии — ИИ проверяет его один раз.
    Статьи считаются одинаковыми, если название в кавычках из одной (не короче 5 букв)
    встречается в заголовке другой. Остальные статьи запоминаются в it["dups"]."""
    kept = []
    for it in queue:
        if it["kind"] != "news":
            kept.append(it)
            continue
        full = _letters(it["title"])
        names = {n for n in (_letters(p) for p in _QUOTED_RE.findall(it["title"])) if len(n) >= 5}
        it["_full"], it["_names"] = full, names
        same = next((k for k in kept if k["kind"] == "news" and (
            any(n in full for n in k["_names"]) or any(n in k["_full"] for n in names))), None)
        if same:
            same.setdefault("dups", []).append(it["key"])
            same["_names"] |= names
            log(f"  та же новость, что «{same['title'][:50]}»: {it['title'][:60]}")
            continue
        kept.append(it)
    return kept


def run_events(st):
    bootstrap_recent(st)
    queue = collect(st)
    posted = hot = checked = 0
    for it in queue:
        if checked >= MAX_CHECKS_PER_RUN or (posted >= MAX_POSTS_PER_RUN and hot >= MAX_HOT_POSTS_PER_RUN):
            break
        if posted >= MAX_POSTS_PER_RUN and it["score"] < HOT_SCORE:
            break       # обычные посты на этот запуск набраны; дальше только кандидаты в «горячие»
        log(f"▶ [{it['source']}] {it['title']}  (оценка {it['score']:.0f})")
        try:
            text, img_url, links = fetch_details(it)
        except Exception as e:
            log("  подробности не получены:", str(e)[:200])
            text, img_url, links = "", it.get("image"), ([it["url"]] if it["kind"] != "news" else [])
        checked += 1
        it["tour_of"] = find_tour(st, it)
        if it["tour_of"]:
            log(f"  похоже на гастроли поста {it['tour_of']['mid']} «{it['tour_of'].get('t', '')[:50]}»")
        try:
            data, extra = make_post(it, text, links)
        except Exception as e:
            log("  ИИ недоступен, остановка до следующего запуска:", str(e)[:300])
            break
        st["done"][it["key"]] = now_kst().isoformat()
        for k in it.get("dups", []):                 # другие статьи о том же событии
            st["done"][k] = now_kst().isoformat()
        save_state(st)
        if data.get("skip"):
            log("  пропуск:", data.get("reason", ""))
            continue
        end_s = str(data.get("end_date", "")).strip()
        if re.fullmatch(r"\d{4}-\d{2}-\d{2}", end_s):
            try:
                days_left = (datetime.strptime(end_s, "%Y-%m-%d").date() - now_kst().date()).days
            except ValueError:
                days_left = None
            if days_left is not None and days_left < MIN_DAYS_LEFT:
                log(f"  событие заканчивается {end_s} — уже поздно публиковать, пропуск")
                continue
        is_hot = data.get("priority") == "hot"
        if (is_hot and hot >= MAX_HOT_POSTS_PER_RUN) or (not is_hot and posted >= MAX_POSTS_PER_RUN):
            st["done"].pop(it["key"], None)          # опубликуем в следующий запуск
            for k in it.get("dups", []):
                st["done"].pop(k, None)
            save_state(st)
            log("  лимит постов на этот запуск исчерпан — опубликую в следующий")
            continue
        ekey = re.sub(r"[^a-z0-9-]", "", str(data.get("event_key", "")).lower())[:80]
        if ekey and ekey in st["events"]:
            log("  уже публиковали это событие")
            continue
        sig = event_sig(data.get("venue_ko"), data.get("start_date"))
        if is_duplicate(st, sig):
            log(f"  уже публиковали событие в этом месте с той же датой ({sig}) — пропуск")
            continue
        # официальная ссылка
        link = None
        try:
            idx = int(data.get("link_index"))
            if 0 <= idx < len(links) and link_ok(links[idx], it):
                link = links[idx]
            elif 0 <= idx < len(links):
                log(f"  ссылка от ИИ не официальная ({links[idx][:80]}) — ищу другую")
        except (TypeError, ValueError):
            pass
        if not link:
            # сначала билетные сервисы и госсайты, затем официальные сайты мест (не СМИ и не блоги)
            ranked = sorted(extra, key=lambda u: not any(
                urllib.parse.urlparse(u).netloc.lower().endswith(d) for d in TRUSTED_LINK_DOMAINS))
            for u in ranked:
                if link_ok(u, it):
                    link = u
                    break
        if not link:
            log("  нет официальной ссылки на билеты — пропуск")
            continue
        target, is_addr = navigator_target(it, text, data.get("venue_ko", ""),
                                           SIDO_RU.get(str(data.get("city_ru", "")).strip()))
        if not target:
            log("  место проведения не подтверждено официальным источником — пропуск")
            continue
        log(f"  навигатор: {'адрес' if is_addr else 'название места'} «{target}»")
        if it.get("tour_of") and data.get("same_tour") in (True, "true"):
            try:
                merged = merge_tour(st, it["tour_of"], data, link, target)
            except Exception as e:
                merged = False
                log("  не удалось дописать город в пост гастролей:", str(e)[:200])
            if merged:
                if ekey:
                    st["events"][ekey] = now_kst().isoformat()
                st["events"][it["norm"]] = now_kst().isoformat()
                remember_event(st, it["tour_of"].get("t", ""), data.get("venue_ko", ""),
                               data.get("start_date", ""), sig, end=str(data.get("end_date", "")).strip(),
                               city=str(data.get("city_ru", "")).strip())
                save_state(st)
                log(f"  ✅ город добавлен в пост гастролей {it['tour_of']['mid']}")
                continue
            log("  в пост гастролей не поместилось — публикую отдельным постом")
        # официальная афиша обязательна: без неё не публикуем
        if it["kind"] in ("news", "seasonal"):
            img_url = None                       # фото из СМИ не берём — только официальная афиша
            if any(urllib.parse.urlparse(link).netloc.lower().endswith(d) for d in TICKET_DOMAINS):
                try:
                    img_url = poster_image(get_text(link, timeout=20), link)
                except Exception:
                    img_url = None
        photo = get_image(img_url, None)
        if not photo:
            log("  нет официальной афиши — пропуск")
            continue
        photo_hash = hashlib.sha1(photo).hexdigest()
        if photo_hash in st.setdefault("img_hashes", []):
            log("  эта картинка уже была в другом посте (заглушка сайта, а не афиша) — пропуск")
            continue
        post = sanitize(proofread(str(data.get("post", "")).strip()))
        body, _, tags = post.rpartition("\n")
        if not tags.strip().startswith("#"):
            body, tags = post, ""
        label = "Официальная страница" if it["kind"] == "expo" else "Билеты и подробности"
        post = (f"{body.rstrip()}\n\n{navigator_hint(is_addr)}"
                f"\n\n🔗 <a href=\"{html.escape(link, quote=True)}\">{label}</a>"
                + (f"\n\n{tags.strip()}" if tags.strip() else ""))
        if posted + hot > 0:
            time.sleep(PAUSE_BETWEEN_POSTS)
        try:
            mid, is_caption, sent_text = publish(post, photo, navigator_message(target, is_addr,
                                                                                last=not is_hot))
        except Exception as e:
            log("  ошибка публикации:", str(e)[:300])
            continue
        st["img_hashes"].append(photo_hash)
        del st["img_hashes"][:-300]
        if is_hot:
            send_poll(post)
        end_date = str(data.get("end_date", "")).strip()
        if mid and re.fullmatch(r"\d{4}-\d{2}-\d{2}", end_date):
            st["posted"][str(mid)] = {"end": end_date, "caption": is_caption, "text": sent_text}
        if is_hot:
            hot += 1
        else:
            posted += 1
        st["events"][ekey or it["norm"]] = now_kst().isoformat()
        st["events"][it["norm"]] = now_kst().isoformat()
        title = next((l.strip() for l in strip_tags(post).splitlines() if l.strip()), it["title"])
        remember_event(st, title, data.get("venue_ko", ""), data.get("start_date", ""), sig,
                       mid=mid, end=end_date, sale=str(data.get("sale_open", "")).strip(),
                       city=str(data.get("city_ru", "")).strip(), tk=tour_key(it["title"]))
        try:
            site_add({"mid": mid, "title": title, "text": sent_text, "start": data.get("start_date", ""),
                      "end": end_date, "city": str(data.get("city_ru", "")).strip(), "place": target,
                      "is_addr": is_addr, "link": link, "img": img_url or "",
                      "posted": now_kst().isoformat(timespec="seconds")})
        except Exception as e:
            log("  сайт: событие не сохранено:", str(e)[:200])
        tiktok_enqueue(st, mid, title, sent_text, img_url or "", str(data.get("city_ru", "")).strip(),
                       hot=is_hot, score=it.get("score", 0), end=end_date)
        save_state(st)
        log("  ✅ опубликовано" + (" (🔥 популярное)" if is_hot else ""))
    log(f"Готово: опубликовано {posted + hot} (популярных {hot}), проверено ИИ {checked}")


SEASON_TOPICS = {
    (11, 12, 1, 2, 3): "горнолыжные курорты Кореи (открытие сезона, работающие трассы, цены на "
                       "ски-пассы, аренду, акции и скидки), а также катки и зимние фестивали",
    (6, 7, 8): "аквапарки и пляжи Кореи (даты открытия, цены, акции и скидки, часы работы)",
    (4, 5): "фестивали цветения и весенние места отдыха Кореи (даты, места, как добраться)",
    (9, 10): "осенние фестивали и места любования кленами в Корее (даты, места, цены)",
}


def run_seasonal(st):
    month = now_kst().month
    topic = next((t for ms, t in SEASON_TOPICS.items() if month in ms), None)
    week = now_kst().strftime("%G-W%V")
    if not topic or st.get("seasonal_last") == week:
        log("Сезонный обзор на этой неделе уже был или не по сезону")
        return
    prompt = (f"{STYLE}\nСегодня {now_kst():%Y-%m-%d} (KST).\nСделай сезонный обзор-подборку: {topic}. "
              "С помощью поиска Google найди АКТУАЛЬНУЮ информацию на эту неделю: 3–6 мест, по каждому "
              "строка: название (город/провинция) — статус/дата открытия — цена — акция. Укажи только то, "
              "что подтверждено официальными или свежими источниками. Пост до 950 символов, в конце "
              "хэштеги. Официальные ссылки мест верни в \"extra_links\", корейские названия мест (как на их "
              "официальных сайтах) — в \"places_ko\": [\"...\"]. " + ANSWER_FORMAT)
    try:
        out, sources = gemini(prompt, search=True)
    except Exception as e:
        log("Сезонный обзор: ИИ недоступен:", e)
        return
    if not _search_ok:
        log("Сезонный обзор требует поиска Google в Gemini, а он недоступен — пропуск")
        return
    data = parse_json(out)
    if data.get("skip"):
        log("Сезонный обзор пропущен:", data.get("reason"))
        return
    links = [u for u in data.get("extra_links", []) if isinstance(u, str)][:4]
    post = sanitize(str(data.get("post", "")).strip())
    if links:
        post += "\n\n" + "\n".join(f"🔗 <a href=\"{html.escape(u, quote=True)}\">"
                                   f"{html.escape(urllib.parse.urlparse(u).netloc)}</a>" for u in links)
    names = [squash(n) for n in data.get("places_ko", []) if isinstance(n, str) and squash(n)][:6]
    if names:
        post += ("\n\n🧭 Названия мест для навигатора — следующими сообщениями 👇 Нажмите, чтобы скопировать, "
                 "и вставьте в поиск Naver Map или Kakao Map.")
    publish(post, None, nav=False if names else None)
    for i, n in enumerate(names):
        addr = kakao_lookup(n)
        tg("sendMessage", {"chat_id": CHANNEL,
                           "text": navigator_message(addr or n, bool(addr), last=(i == len(names) - 1)),
                           "parse_mode": "HTML"})
    st["seasonal_last"] = week
    save_state(st)
    log("✅ сезонный обзор опубликован")


# ---------- сайт-зеркало (GitHub Pages, папка docs/) ----------
SITE_DIR = "docs"
SITE_URL = os.environ.get("SITE_URL", "https://k-afisha.github.io").rstrip("/")
# сайт публикует отдельное хранилище k-afisha/k-afisha.github.io: каждые 30 минут забирает папку docs отсюда
SITE_DATA = os.path.join(SITE_DIR, "events.json")
CHANNEL_URL = f"https://t.me/{CHANNEL.lstrip('@')}"

SITE_CSS = """
:root{--bg:#f6f4f1;--card:#fff;--text:#1d1b19;--muted:#6b665f;--accent:#d6336c;--line:#e7e2db}
@media (prefers-color-scheme:dark){:root{--bg:#141312;--card:#1f1d1b;--text:#f1ede8;--muted:#a59e95;
--accent:#ff6b9a;--line:#33302c}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--text);
font:16px/1.55 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Arial,sans-serif}
a{color:var(--accent)}.wrap{max-width:860px;margin:0 auto;padding:0 16px}
header{padding:28px 0 12px}header a{text-decoration:none;color:var(--text)}
h1{font-size:28px;line-height:1.2;margin:0 0 6px}.sub{color:var(--muted);margin:0 0 16px}
.cta{display:inline-block;background:var(--accent);color:#fff;text-decoration:none;font-weight:600;
padding:10px 18px;border-radius:999px}
.chips{display:flex;flex-wrap:wrap;gap:8px;margin:18px 0}.chip{border:1px solid var(--line);
background:var(--card);color:var(--text);border-radius:999px;padding:5px 12px;cursor:pointer;font:inherit}
.chip.on{background:var(--text);color:var(--bg)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(240px,1fr));gap:16px;margin:8px 0 32px}
.card{background:var(--card);border:1px solid var(--line);border-radius:14px;overflow:hidden;
text-decoration:none;color:var(--text);display:flex;flex-direction:column}
.card img{width:100%;aspect-ratio:3/4;object-fit:cover;background:var(--line)}
.card .b{padding:12px}.card .d{color:var(--accent);font-weight:600;font-size:14px}
.card .t{font-weight:600;margin-top:4px}.card .c{color:var(--muted);font-size:14px}
h2{font-size:20px;margin:28px 0 8px}.post{background:var(--card);border:1px solid var(--line);
border-radius:14px;padding:18px;margin:12px 0 20px;overflow-wrap:anywhere}
.post img{max-width:100%;border-radius:10px;display:block;margin:0 auto 14px}
.addr{background:var(--card);border:1px dashed var(--accent);border-radius:10px;padding:12px;margin:0 0 20px}
.addr code{font-size:17px;user-select:all}.done{color:var(--muted);font-weight:600}
footer{color:var(--muted);font-size:14px;padding:24px 0 40px;border-top:1px solid var(--line);margin-top:24px}
"""


def site_load():
    try:
        with open(SITE_DATA, encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, list) else []
    except (OSError, ValueError):
        return []


def site_save(events):
    os.makedirs(SITE_DIR, exist_ok=True)
    with open(SITE_DATA, "w", encoding="utf-8") as f:
        json.dump(events, f, ensure_ascii=False, indent=0)


def site_add(ev):
    events = [e for e in site_load() if str(e.get("mid")) != str(ev.get("mid"))]
    events.append(ev)
    site_save(events)


def site_backfill(st):
    """Один раз: переносим на сайт посты, которые уже есть в seen.json → posted."""
    if os.path.exists(SITE_DATA) or not st.get("posted"):
        return
    events = []
    for mid, p in st["posted"].items():
        text = p.get("text", "")
        lines = [l.strip() for l in strip_tags(text).splitlines() if l.strip()]
        place = next((l for l in lines if l.startswith("📍")), "")
        ko = re.findall(r"\(([^()]*[가-힣][^()]*)\)", place)
        href = re.search(r'href="([^"]+)"', text)
        events.append({"mid": int(mid), "title": lines[0] if lines else "", "text": text, "start": "",
                       "end": p.get("end", ""), "city": "", "place": ko[-1] if ko else "",
                       "is_addr": False, "link": html.unescape(href.group(1)) if href else "",
                       "img": "", "posted": ""})
    site_save(events)
    log(f"Сайт: перенесено старых постов: {len(events)}")


def _d(s):
    d = parse_dt(s)
    return d.date() if d else None


def date_label(ev):
    s, e = _d(ev.get("start")), _d(ev.get("end"))
    if s and e and e > s:
        return f"{s.day} {MONTHS[s.month]} – {e.day} {MONTHS[e.month]} {e.year}"
    if s or e:
        x = s or e
        return ("" if s else "до ") + f"{x.day} {MONTHS[x.month]} {x.year}"
    return ""


CITY_TAGS = set(SIDO_RU) | {"Пхохан", "Кёнджу", "Чонджу", "Чхонан", "Чханвон", "Андон", "Канныдо", "Каннын",
                             "Сокчхо", "Пхёнчхан", "Ёсу", "Мокпхо", "Ульджин", "Кимхэ", "Пхаджу", "Инчхон"}


def site_repair(events):
    """Старым записям (перенесённым из Telegram) один раз ищем афишу и город."""
    changed = False
    for ev in events:
        if not ev.get("city"):
            tag = next((t for t in re.findall(r"#(\w+)", strip_tags(ev.get("text", ""))) if t in CITY_TAGS), "")
            if tag:
                ev["city"] = tag
                changed = True
        if ev.get("img") and GENERIC_IMG.search(ev["img"]):     # заглушка сайта вместо афиши — ищем заново
            ev["img"], ev["img_try"] = "", False
            changed = True
        if ev.get("img") or ev.get("img_try") or not link_ok(ev.get("link", "")):
            continue
        ev["img_try"] = True
        changed = True
        link = ev["link"]
        try:
            m = re.search(r"ticket\.yes24\.com/New/Notice/NoticeMain\.aspx#id=(\d+)", link)
            if m:
                _, ev["img"], _ = fetch_details({"source": "YES24 Ticket", "yes24_id": m.group(1),
                                                 "url": link, "kind": "ticket"})
            else:
                ev["img"] = poster_image(get_text(link, timeout=20), link) or ""
        except Exception as e:
            log(f"  сайт: афиша для {ev.get('mid')} не найдена:", str(e)[:120])
        ev["img"] = ev.get("img") or ""
    return changed


def post_body_html(text):
    """Текст поста (HTML Telegram) → HTML страницы: без подсказки про навигатор и черты."""
    lines = [l for l in (text or "").split("\n")
             if not l.strip().startswith("🧭") and SEPARATOR not in l]
    body = "\n".join(lines).strip()
    body = body.replace("<a href=", '<a rel="nofollow noopener" target="_blank" href=')
    return re.sub(r"\n{3,}", "\n\n", body).replace("\n", "<br>\n")


def page(title, desc, url, body, image="", extra_head=""):
    e = html.escape
    return ("<!doctype html>\n<html lang=\"ru\"><head><meta charset=\"utf-8\">"
            "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">"
            f"<title>{e(title)}</title><meta name=\"description\" content=\"{e(desc, quote=True)}\">"
            f"<link rel=\"canonical\" href=\"{e(url, quote=True)}\">"
            f"<meta property=\"og:title\" content=\"{e(title, quote=True)}\">"
            f"<meta property=\"og:description\" content=\"{e(desc, quote=True)}\">"
            f"<meta property=\"og:url\" content=\"{e(url, quote=True)}\"><meta property=\"og:type\" content=\"website\">"
            + (f"<meta property=\"og:image\" content=\"{e(image, quote=True)}\">" if image else "")
            + f"<style>{SITE_CSS}</style>{extra_head}</head><body><div class=\"wrap\">"
            "<header><a href=\"" + SITE_URL + "/\"><h1>К-Афиша</h1></a>"
            "<p class=\"sub\">События в Корее на русском: концерты, мюзиклы, выставки, фестивали</p>"
            f"<a class=\"cta\" href=\"{CHANNEL_URL}\">Подписаться в Telegram</a></header>"
            f"{body}<footer>Анонсы публикуются в Telegram-канале <a href=\"{CHANNEL_URL}\">{e(CHANNEL)}</a>. "
            "Билеты покупайте только по официальным ссылкам. Условия и цены уточняйте у организатора."
            "</footer></div></body></html>\n")


def write_if_changed(path, text):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    try:
        with open(path, encoding="utf-8") as f:
            if f.read() == text:
                return
    except OSError:
        pass
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def event_page(ev, today):
    e = html.escape
    title = short_title(ev.get("title", "")) or "Событие"
    when = date_label(ev)
    city = ev.get("city", "")
    url = f"{SITE_URL}/e/{ev['mid']}.html"
    plain = [l.strip() for l in strip_tags(ev.get("text", "")).splitlines() if l.strip()]
    desc = next((l for l in plain[1:] if not l[:1] in "📅🕐📍💰🎟⏱🧭🔗#"), "")[:155]
    head_title = f"{title}" + (f" — {city}" if city else "") + (f", {when}" if when else "") + " | К-Афиша"
    end = _d(ev.get("end")) or _d(ev.get("start"))
    done = bool(end and end < today)
    img = ev.get("img", "")
    body = ""
    if done:
        body += "<p class=\"done\">❌ Мероприятие завершилось</p>"
    body += "<article class=\"post\">"
    if img:
        body += (f"<img src=\"{e(img, quote=True)}\" alt=\"{e(title, quote=True)}\" "
                 "referrerpolicy=\"no-referrer\" loading=\"lazy\">")
    body += post_body_html(ev.get("text", "")) + "</article>"
    if ev.get("place"):
        label = "Адрес для навигатора" if ev.get("is_addr") else "Место (найдите в Naver/Kakao Map)"
        body += f"<div class=\"addr\">🧭 {label}:<br><code>{e(ev['place'])}</code></div>"
    body += (f"<p><a class=\"cta\" href=\"{CHANNEL_URL}/{ev['mid']}\">Открыть пост в Telegram</a></p>"
             "<div class=\"addr\">🔔 <b>Не пропускайте новые события в Корее.</b> Концерты, мюзиклы и выставки "
             "на русском, напоминания об открытии продаж — в Telegram-канале "
             f"<a href=\"{CHANNEL_URL}\">{e(CHANNEL)}</a>.<br><br>"
             f"<a class=\"cta\" href=\"{CHANNEL_URL}\">Подписаться бесплатно</a></div>"
             f"<p><a href=\"{SITE_URL}/\">← Все события</a></p>")
    ld = {"@context": "https://schema.org", "@type": "Event", "name": title,
          "description": desc, "url": url,
          "eventAttendanceMode": "https://schema.org/OfflineEventAttendanceMode",
          "eventStatus": "https://schema.org/EventScheduled"}
    if _d(ev.get("start")):
        ld["startDate"] = ev["start"]
    if _d(ev.get("end")):
        ld["endDate"] = ev["end"]
    if ev.get("place"):
        ld["location"] = {"@type": "Place", "name": ev["place"],
                          "address": {"@type": "PostalAddress", "addressCountry": "KR",
                                      "streetAddress" if ev.get("is_addr") else "addressLocality":
                                          ev["place"] if ev.get("is_addr") else (city or ev["place"])}}
    if img:
        ld["image"] = [img]
    if ev.get("link"):
        ld["offers"] = {"@type": "Offer", "url": ev["link"]}
    extra = ("<script type=\"application/ld+json\">"
             + json.dumps(ld, ensure_ascii=False).replace("</", "<\\/") + "</script>")
    return page(head_title, desc or head_title, url, body, img, extra)


def build_site(st):
    site_backfill(st)
    events = [ev for ev in site_load() if ev.get("mid")]
    if site_repair(events):
        site_save(events)
    events = [ev for ev in events if link_ok(ev.get("link", ""))]   # без официальной ссылки — не показываем
    if not events:
        return
    today = now_kst().date()
    keep = set()
    for ev in events:
        keep.add(f"{ev['mid']}.html")
        write_if_changed(os.path.join(SITE_DIR, "e", f"{ev['mid']}.html"), event_page(ev, today))
    for name in os.listdir(os.path.join(SITE_DIR, "e")):
        if name.endswith(".html") and name not in keep:
            os.remove(os.path.join(SITE_DIR, "e", name))     # страница события, которое убрали с сайта

    def key(ev):
        return (_d(ev.get("start")) or _d(ev.get("end")) or today, str(ev.get("mid")))

    upcoming = sorted([ev for ev in events if (_d(ev.get("end")) or _d(ev.get("start")) or today) >= today],
                      key=key)
    past = sorted([ev for ev in events if ev not in upcoming], key=key, reverse=True)[:60]
    e = html.escape

    def cards(lst):
        out = []
        for ev in lst:
            img = ev.get("img", "")
            out.append(f"<a class=\"card\" data-city=\"{e(ev.get('city', ''), quote=True)}\" "
                       f"href=\"{SITE_URL}/e/{ev['mid']}.html\">"
                       + (f"<img src=\"{e(img, quote=True)}\" alt=\"\" loading=\"lazy\" "
                          "referrerpolicy=\"no-referrer\">" if img else "")
                       + f"<div class=\"b\"><div class=\"d\">{e(date_label(ev))}</div>"
                       f"<div class=\"t\">{e(short_title(ev.get('title', '')))}</div>"
                       f"<div class=\"c\">{e(ev.get('city', ''))}</div></div></a>")
        return "<div class=\"grid\">" + "".join(out) + "</div>"

    cities = sorted({ev.get("city") for ev in upcoming if ev.get("city")})
    chips = ("<div class=\"chips\"><button class=\"chip on\" data-c=\"\">Все города</button>"
             + "".join(f"<button class=\"chip\" data-c=\"{e(c, quote=True)}\">{e(c)}</button>" for c in cities)
             + "</div>") if cities else ""
    script = ("<script>document.querySelectorAll('.chip').forEach(function(b){b.onclick=function(){"
              "document.querySelectorAll('.chip').forEach(function(x){x.classList.remove('on')});"
              "b.classList.add('on');var c=b.getAttribute('data-c');"
              "document.querySelectorAll('#up .card').forEach(function(k){"
              "k.style.display=(!c||k.getAttribute('data-city')===c)?'':'none'})}})</script>")
    body = (f"<h2>Ближайшие события</h2>{chips}<div id=\"up\">{cards(upcoming)}</div>"
            + (f"<h2>Прошедшие</h2>{cards(past)}" if past else "") + script)
    write_if_changed(os.path.join(SITE_DIR, "index.html"),
                     page("К-Афиша — концерты, мюзиклы и выставки в Корее на русском",
                          "Афиша событий в Корее на русском языке: концерты K-pop и мировых звёзд, мюзиклы, "
                          "выставки и фестивали в Сеуле, Пусане и других городах. Даты, цены, билеты.",
                          SITE_URL + "/", body))
    urls = [SITE_URL + "/"] + [f"{SITE_URL}/e/{ev['mid']}.html" for ev in events]
    write_if_changed(os.path.join(SITE_DIR, "sitemap.xml"),
                     "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
                     "<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n"
                     + "".join(f"<url><loc>{html.escape(u)}</loc></url>\n" for u in urls) + "</urlset>\n")
    write_if_changed(os.path.join(SITE_DIR, "robots.txt"),
                     f"User-agent: *\nAllow: /\nSitemap: {SITE_URL}/sitemap.xml\n")
    write_if_changed(os.path.join(SITE_DIR, ".nojekyll"), "")
    write_if_changed(os.path.join(SITE_DIR, f"{INDEXNOW_KEY}.txt"), INDEXNOW_KEY)
    write_service_pages(st)
    log(f"Сайт обновлён: событий {len(events)} (ближайших {len(upcoming)})")
    try:
        indexnow_ping(st, urls)
    except Exception as e:
        log("IndexNow: не удалось:", str(e)[:200])


PRIVACY_HTML = """<h2>Политика конфиденциальности / Privacy Policy</h2>
<p>К-Афиша — некоммерческий проект: Telegram-канал @k_afiisha, сайт k-afisha.github.io и связанные
аккаунты в соцсетях публикуют анонсы мероприятий в Корее на русском языке.</p>
<p>Сайт не собирает персональные данные посетителей, не использует cookies, формы и счётчики.</p>
<p>Для публикации анонсов в TikTok владелец проекта один раз разрешает приложению «K-Afisha» доступ к
<b>своему собственному</b> аккаунту TikTok. Приложение получает только данные, нужные для публикации:
идентификатор аккаунта, базовые сведения профиля и ключи доступа. Ключи хранятся в зашифрованном виде и
используются только для публикации анонсов от имени владельца. Данные других пользователей TikTok
приложение не запрашивает, не хранит и никому не передаёт.</p>
<p>Отозвать доступ можно в любой момент в настройках TikTok (Настройки → Безопасность → Приложения).
По вопросам — через Telegram-канал @k_afiisha.</p>
<hr>
<p>K-Afisha is a non-commercial project that publishes announcements of events in Korea in Russian
(Telegram channel @k_afiisha, website k-afisha.github.io and related social accounts). The website collects
no personal data and uses no cookies or analytics. The TikTok app "K-Afisha" is used only by the project owner
to post announcements to the owner's own TikTok account; it receives only the account ID, basic profile info
and access tokens, which are stored encrypted and used solely for posting. No data of other users is requested,
stored or shared. Access can be revoked at any time in TikTok settings. Contact: Telegram @k_afiisha.</p>"""

TERMS_HTML = """<h2>Условия использования / Terms of Service</h2>
<p>Материалы К-Афиши — информационные анонсы мероприятий в Корее. Даты, цены и условия могут измениться:
перед покупкой билетов проверяйте их на официальной странице организатора, ссылка на которую дана в каждом анонсе.
Афиши принадлежат организаторам мероприятий и публикуются в исходном виде для анонса.</p>
<p>Проект не продаёт билеты и не отвечает за действия организаторов и билетных сервисов.
Приложение «K-Afisha» для TikTok используется только владельцем проекта для публикации анонсов в собственный
аккаунт.</p>
<hr>
<p>K-Afisha provides informational announcements of events in Korea. Dates, prices and conditions may change;
always check the official organizer page linked in each announcement before buying tickets. Event posters belong
to their organizers and are shown unchanged for announcement purposes. The project does not sell tickets and is
not responsible for organizers or ticketing services. The TikTok app "K-Afisha" is used only by the project owner
to publish announcements to the owner's own account. Contact: Telegram @k_afiisha.</p>"""

TIKTOK_CALLBACK_HTML = """<h2>Подключение TikTok</h2>
<p id="msg">Нет кода. Эта страница открывается после разрешения доступа в TikTok.</p>
<p><code id="code" style="word-break:break-all;font-size:15px"></code></p>
<script>
var p=new URLSearchParams(location.search),c=p.get('code'),e=p.get('error');
if(c){document.getElementById('msg').textContent='Готово! Скопируйте код ниже и запустите бота с режимом tiktok-code:КОД (код действует несколько минут).';
document.getElementById('code').textContent='tiktok-code:'+c;}
else if(e){document.getElementById('msg').textContent='TikTok вернул ошибку: '+e+' '+(p.get('error_description')||'');}
</script>"""


def write_service_pages(st):
    """Служебные страницы для TikTok и список афиш, копии которых сайт готовит для TikTok."""
    write_if_changed(os.path.join(SITE_DIR, "privacy.html"),
                     page("Политика конфиденциальности — К-Афиша", "Политика конфиденциальности К-Афиши",
                          SITE_URL + "/privacy.html", PRIVACY_HTML))
    write_if_changed(os.path.join(SITE_DIR, "terms.html"),
                     page("Условия использования — К-Афиша", "Условия использования К-Афиши",
                          SITE_URL + "/terms.html", TERMS_HTML))
    write_if_changed(os.path.join(SITE_DIR, "tiktok", "index.html"),
                     page("Подключение TikTok — К-Афиша", "Служебная страница", TIKTOK_REDIRECT,
                          TIKTOK_CALLBACK_HTML, extra_head="<meta name=\"robots\" content=\"noindex\">"))
    q = [{"mid": x["mid"], "img": x["img"]} for x in st.get("tiktok", {}).get("queue", []) if x.get("img")]
    write_if_changed(os.path.join(SITE_DIR, "tiktok.json"), json.dumps(q, ensure_ascii=False) + "\n")


# IndexNow: сообщаем Яндексу, Bing и др. о новых страницах сайта (ключ публичный — это не секрет)
INDEXNOW_KEY = "089eba0a4ff94d3e80ed2c2a0461908a"
INDEXNOW_MAX_PER_RUN = 20


def _site_live(url):
    try:
        http(url, timeout=15, max_bytes=200_000)
        return True
    except Exception:
        return False


def indexnow_ping(st, urls):
    """Страница появляется на сайте через 30–60 мин после поста (сайт публикуется отдельно),
    поэтому отправляем только те адреса, которые уже открываются."""
    sent = st.setdefault("indexnow_sent", [])
    new = [u for u in urls if u not in sent][:INDEXNOW_MAX_PER_RUN]
    if not new:
        return
    key_url = f"{SITE_URL}/{INDEXNOW_KEY}.txt"
    if not _site_live(key_url):
        log("IndexNow: файл ключа ещё не опубликован на сайте — отправлю позже")
        return
    live = [u for u in new if _site_live(u)]
    if not live:
        return
    payload = {"host": urllib.parse.urlparse(SITE_URL).netloc, "key": INDEXNOW_KEY,
               "keyLocation": key_url, "urlList": live}
    req = urllib.request.Request("https://api.indexnow.org/indexnow",
                                 data=json.dumps(payload).encode(),
                                 headers={"Content-Type": "application/json; charset=utf-8"})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            code = r.status
    except urllib.error.HTTPError as e:
        code = e.code
    if code in (200, 202):
        sent.extend(live)
        del sent[:-2000]
        log(f"IndexNow: отправлено страниц: {len(live)}")
    else:
        log(f"IndexNow: ответ {code} — повторю в следующий запуск")


# ---------- TikTok: каждая афиша из канала — фото-постом в TikTok ----------
# Картинку TikTok забирает только с подтверждённого сайта: бот пишет список в docs/tiktok.json,
# сайт (k-afisha/k-afisha.github.io → deploy.yml + tt_images.py) кладёт копию афиши в /tt/<номер>.jpg
# (JPEG, не больше 1080p — требование TikTok). Когда картинка открывается — бот публикует.
TIKTOK_CLIENT_KEY = os.environ.get("TIKTOK_CLIENT_KEY", "").strip()       # strip: при копировании часто цепляется перенос строки
TIKTOK_CLIENT_SECRET = os.environ.get("TIKTOK_CLIENT_SECRET", "").strip()
TIKTOK_REDIRECT = SITE_URL + "/tiktok/"
TIKTOK_SCOPES = "user.info.basic,video.publish,video.upload"
TIKTOK_PER_RUN = 2           # постов в TikTok за запуск (лимит API — 6 запросов в минуту)
TIKTOK_QUEUE_DAYS = 4        # афиши старше — в TikTok уже не отправляем
TIKTOK_DRAFT_DAYS = 7        # если прямая публикация запрещена (приложение без аудита) — столько дней черновики
TIKTOK_MUSIC = True          # TikTok сам подбирает музыку к фото (сильно помогает охватам)
TIKTOK_TAGS = "#корея #южнаякорея #русскиевкорее #афиша #кафиша"
TIKTOK_API = "https://open.tiktokapis.com/v2/"


# Основной путь с 19.12.2026 — через Buffer (официальный партнёр TikTok): своё приложение без аудита
# публиковать не может, а аудит TikTok не даёт приложениям «только для своего аккаунта».
BUFFER_API_KEY = os.environ.get("BUFFER_API_KEY", "").strip()
BUFFER_API = "https://api.buffer.com"
# Почему так редко: 19–31.12.2026 при 8 роликах в день после 6-го TikTok почти переставал их показывать (0–2 просмотра),
# а в дни с 1–4 роликами каждый набирал 162–682. Buffer тоже советует 1–3 в день.
BUFFER_GAP_MIN = 235         # примерно раз в 4 часа (≈11:00, 15:00, 19:00)
BUFFER_DAY_MAX = 3           # не больше 3 за календарный день по Корее
BUFFER_QUIET = (0, 11)       # с полуночи до 11:00 по Корее не публикуем
# Афиша уходит в TikTok видеороликом (8 секунд: афиша целиком, без изменений, на тёмном фоне 9:16).
# Почему не фото: с 19.12.2026 у Buffer сбой «TikTok photo posts failing to publish», видео не затронуто.
# Если ffmpeg нет (запуск с компьютера) — отправляем фото, как раньше.
BUFFER_VIDEO = True
BUFFER_VIDEO_SEC = 8
# Фоновая музыка роликов: Kevin MacLeod (incompetech.com), лицензия CC BY 4.0 — бесплатно для любых видео,
# обязательна подпись с автором (бот добавляет её в описание). Песни исполнителей с афиш вшивать нельзя:
# TikTok распознаёт чужую музыку, глушит ролики и даёт аккаунту предупреждения (вплоть до блокировки).
MUSIC_URL = "https://incompetech.com/music/royalty-free/mp3-royaltyfree/{}.mp3"
MUSIC = {
    "classic": ["Gymnopedie No 1", "Canon in D Major"],                         # классика, органная, камерная
    "calm": ["Dreamer", "Wallpaper", "Airport Lounge"],                          # выставки, спектакли, фестивали
    "pop": ["Hyperfun", "Pamgaea", "Funky Chunk", "Inspired", "Life of Riley"],  # концерты, мюзиклы, шоу
}
MUSIC_CLASSIC = re.compile(r"классич|симфон|оркестр|фортепиан|пианист|скрипач|виолонч|органн|орган\b|опер[аыуе]\b|"
                           r"클래식|오케스트라|교향|피아노|바이올린|첼로|리사이틀|오페라", re.I)
MUSIC_CALM = re.compile(r"выставк|экспозиц|музе[йя]|спектакл|драм|театр|фестивал|ярмарк|전시|연극|축제|박람회", re.I)


def tiktok_on():
    return bool(BUFFER_API_KEY or (TIKTOK_CLIENT_KEY and TIKTOK_CLIENT_SECRET))


def _buf_req(url, payload, extra=None, timeout=60):
    h = {"Content-Type": "application/json", "Authorization": "Bearer " + BUFFER_API_KEY,
         "User-Agent": "k-afisha-bot"}
    h.update(extra or {})
    req = urllib.request.Request(url, data=json.dumps(payload).encode(), headers=h)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, json.loads(r.read().decode() or "{}")
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read().decode() or "{}")
        except ValueError:
            return e.code, {}


def _buf_gql(query, variables=None):
    code, res = _buf_req(BUFFER_API, {"query": query, "variables": variables or {}})
    errs = res.get("errors")
    if code >= 400 or errs:
        msg = "; ".join(f"{(x.get('extensions') or {}).get('code', '')} {x.get('message', '')}"
                        for x in (errs or [])) or f"HTTP {code}"
        raise RuntimeError(msg[:300])
    return res.get("data") or {}


def buf_channel(st):
    """Организация и канал TikTok в Buffer (запоминаем, чтобы не спрашивать каждый раз)."""
    b = st.setdefault("tiktok", {}).setdefault("buffer", {})
    if b.get("org") and b.get("channel"):
        return b["org"], b["channel"]
    orgs = _buf_gql("query { account { organizations { id name } } }")["account"]["organizations"]
    for o in orgs:
        chans = _buf_gql("query { channels(input: {organizationId: %s}) "
                         "{ id service name isQueuePaused } }" % json.dumps(o["id"]))["channels"]
        for c in chans:
            if "tiktok" in str(c.get("service", "")).lower():
                b.update({"org": o["id"], "channel": c["id"], "name": c.get("name", "")})
                log(f"Buffer: канал TikTok «{c.get('name', '')}» найден"
                    + (" (очередь на паузе!)" if c.get("isQueuePaused") else ""))
                return b["org"], b["channel"]
    raise RuntimeError("в Buffer не подключён TikTok")


def buf_upload(org, url):
    """Buffer сам скачивает картинку по ссылке; возвращает id файла."""
    name = f"poster{os.path.splitext(urllib.parse.urlparse(url).path)[1].lower() or '.jpg'}"
    if not re.fullmatch(r"poster\.(jpe?g|png|webp|jfif|avif|heic)", name):
        name = "poster.jpg"
    code, res = _buf_req("https://uploads.buffer.com/uploads/url",
                         {"url": url, "metadata": {"name": name, "organizationId": org}},
                         extra={"Prefer": "wait=30"}, timeout=60)
    if code >= 400 or not res.get("id"):
        raise RuntimeError(f"картинка не загрузилась в Buffer: HTTP {code} {str(res)[:200]}")
    return _buf_wait(org, res["id"], res.get("status", "ready"))


def _buf_wait(org, aid, status, rounds=6):
    """Ждём, пока Buffer обработает загруженный файл."""
    wait = 5
    for _ in range(rounds):
        if status == "ready":
            return aid
        if status == "failed":
            raise RuntimeError("Buffer не смог обработать файл")
        time.sleep(wait)
        wait = min(wait * 2, 30)
        edges = _buf_gql("query { assets(input: {organizationId: %s, ids: [%s]}) "
                         "{ edges { node { id status } } } }" % (json.dumps(org), json.dumps(aid)))["assets"]["edges"]
        status = edges[0]["node"]["status"] if edges else "processing"
    raise RuntimeError("Buffer слишком долго обрабатывает файл")


def buf_upload_bytes(org, data, name):
    """Загрузка файла прямо из бота (протокол tus, до 100 МБ одним запросом)."""
    b64 = lambda s: base64.b64encode(s.encode()).decode()
    h = {"Authorization": "Bearer " + BUFFER_API_KEY, "User-Agent": "k-afisha-bot",
         "Tus-Resumable": "1.0.0", "Content-Type": "application/offset+octet-stream",
         "Upload-Length": str(len(data)),
         "Upload-Metadata": f"filename {b64(name)},organizationId {b64(org)}"}
    req = urllib.request.Request("https://uploads.buffer.com/uploads", data=data, headers=h, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=180) as r:
            code, body = r.status, r.read().decode(errors="replace")
    except urllib.error.HTTPError as e:
        raise RuntimeError(f"видео не загрузилось в Buffer: HTTP {e.code} {e.read().decode(errors='replace')[:200]}")
    try:
        res = json.loads(body or "{}")
    except ValueError:
        res = {}
    res = res.get("asset", res) if isinstance(res, dict) else {}
    if not res.get("id"):
        raise RuntimeError(f"видео не загрузилось в Buffer: HTTP {code} {body[:200]}")
    return _buf_wait(org, res["id"], res.get("status", "ready"), rounds=10)


_ffmpeg_path = None


def _ffmpeg():
    """ffmpeg: на GitHub Actions при необходимости ставим сами (бесплатно, ~1 минута)."""
    global _ffmpeg_path
    if _ffmpeg_path is None:
        _ffmpeg_path = shutil.which("ffmpeg") or ""
        if not _ffmpeg_path and os.environ.get("GITHUB_ACTIONS"):
            log("TikTok: ставлю ffmpeg для видео…")
            for cmd in (["sudo", "apt-get", "update", "-qq"],
                        ["sudo", "apt-get", "install", "-y", "-qq", "--no-install-recommends", "ffmpeg"]):
                try:
                    subprocess.run(cmd, check=True, timeout=300, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                except Exception as e:
                    log("TikTok: ffmpeg не установился:", str(e)[:150])
                    break
            _ffmpeg_path = shutil.which("ffmpeg") or ""
    return _ffmpeg_path


def pick_music(item):
    """Трек под жанр события (одно и то же событие — всегда один трек)."""
    text = f"{item.get('title', '')} {item.get('text', '')} {item.get('desc', '')}"
    if MUSIC_CLASSIC.search(text):
        kind = "classic"
    elif re.search(r"мюзикл|뮤지컬|концерт|콘서트|шоу", text, re.I):
        kind = "pop"
    elif MUSIC_CALM.search(text):
        kind = "calm"
    else:
        kind = "pop"
    tracks = MUSIC[kind]
    return tracks[int(item.get("mid") or 0) % len(tracks)]


def music_credit(name):
    return (f"🎵 Музыка: «{name}» Kevin MacLeod (incompetech.com), Licensed under Creative Commons: "
            "By Attribution 4.0 https://creativecommons.org/licenses/by/4.0/")


# ---- оформление ролика (с 21.12.2026): кадр-вопрос «Куда сходить в Пусане 26 января?» (2 с),
# затем афиша в рамке (плавно приближается) и крупные подписи: жанр и город, название, дата, место, цена,
# «Билеты — в Telegram». Афиша — целиком и без изменений, текст только вокруг неё.
# Всё важное — в «безопасной зоне», которую TikTok не закрывает своими кнопками и подписью.
VW, VH, VFPS = 1080, 1920, 30
# три варианта, чередуются: фон, акцент, текст на акценте, мягкий текст
V_STYLES = [((30, 26, 70), (239, 159, 39), (65, 36, 2), (206, 203, 246)),
            ((10, 58, 52), (255, 138, 101), (70, 20, 5), (190, 228, 218)),
            ((74, 20, 48), (255, 205, 86), (70, 45, 0), (246, 205, 222))]
V_WHITE = (255, 255, 255)
V_TOP, V_BOTTOM, V_SIDE = 230, 1480, 80        # безопасная зона кадра
V_HOOK_SEC, V_FADE_SEC = 2.2, 0.3
V_MAX_UPSCALE = 2.5                             # маленькую афишу не растягиваем сильнее — иначе «мыло»
V_GENRES = [("мюзикл", "Мюзикл"), ("спектакл", "Спектакль"), ("опер", "Опера"), ("балет", "Балет"),
            ("выставк", "Выставка"), ("фестивал", "Фестиваль"), ("ярмарк", "Ярмарка"),
            ("классик", "Классический концерт"), ("концерт", "Концерт"), ("шоу", "Шоу")]
_EMOJI = re.compile("[\U0001F000-\U0001FAFF\u2190-\u21FF\u2300-\u23FF\u2460-\u27BF\u2B00-\u2BFF\uFE0F\u200D\u20E3]")
_KO = re.compile(r"[\u1100-\u11FF\u3130-\u318F\uAC00-\uD7A3]")

_pil = None
_font_paths = {}


def _pillow():
    """Pillow для рисования кадров: на GitHub Actions при необходимости ставим сами."""
    global _pil
    if _pil is None:
        try:
            import PIL  # noqa: F401
        except ImportError:
            if os.environ.get("GITHUB_ACTIONS"):
                try:
                    subprocess.run([sys.executable, "-m", "pip", "install", "-q", "pillow"], check=True,
                                   timeout=240, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    import importlib
                    importlib.invalidate_caches()
                except Exception as e:
                    log("TikTok: Pillow не установился:", str(e)[:150])
        try:
            from PIL import Image, ImageDraw, ImageFont
            _pil = (Image, ImageDraw, ImageFont)
        except ImportError:
            _pil = False
    return _pil


def _font_file(weight):
    """Шрифт Montserrat (Google Fonts, свободная лицензия OFL, есть кириллица); запасной — DejaVu."""
    if weight in _font_paths:
        return _font_paths[weight]
    path = ""
    try:
        css = decode(*http(f"https://fonts.googleapis.com/css2?family=Montserrat:wght@{weight}",
                           timeout=20, headers={"User-Agent": "Wget/1.21"})[:2])
        m = re.search(r"url\((https://[^)]+\.ttf)\)", css)
        if m:
            data, _, _ = http(m.group(1), timeout=30, max_bytes=5_000_000)
            path = os.path.join(tempfile.gettempdir(), f"kafisha-montserrat-{weight}.ttf")
            with open(path, "wb") as f:
                f.write(data)
    except Exception as e:
        log(f"TikTok: шрифт Montserrat {weight} не скачался: {str(e)[:120]}")
        path = ""
    if not path:
        name = "DejaVuSans-Bold.ttf" if weight >= 600 else "DejaVuSans.ttf"
        for p in (f"/usr/share/fonts/truetype/dejavu/{name}", f"C:/Windows/Fonts/{'arialbd' if weight >= 600 else 'arial'}.ttf"):
            if os.path.exists(p):
                path = p
                break
    _font_paths[weight] = path
    return path


def _font(weight, size):
    _, _, ImageFont = _pil
    path = _font_file(weight)
    return ImageFont.truetype(path, size) if path else ImageFont.load_default(size)


def _clean_line(s):
    return re.sub(r"\s+", " ", _EMOJI.sub("", s or "")).strip(" ·")


def _no_korean(s):
    """Для кадра — только русский: убираем корейские названия в скобках (они есть в описании)."""
    prev = None
    while prev != s:
        prev, s = s, re.sub(r"\s*\([^()]*[\uAC00-\uD7A3][^()]*\)", "", s)
    s = re.sub(r"[\u3008\u300A\u300C\u300E]", "«", re.sub(r"[\u3009\u300B\u300D\u300F]", "»", s))
    s = re.sub(r"[\u2E80-\u9FFF\uFF00-\uFFEF]", "", _KO.sub("", s))      # таких букв в шрифте нет — были бы квадратики
    s = re.sub(r"\(\s*\)|\[\s*\]|«\s*»", "", s)
    s = re.sub(r"\s+([,;])", r"\1", s)
    m = re.fullmatch(r"(.+?)\s*\(([^()]+)\)\s*", s)                       # «KSPO DOME (KSPO DOME)» — повтор не нужен
    flat = lambda x: re.sub(r"\W+", "", x).lower()
    if m and flat(m.group(2)) in flat(m.group(1)):
        s = m.group(1)
    return re.sub(r"\s{2,}", " ", s).strip(" ,;:–-")


def _city_in(city):
    c = (city or "").strip()
    if not c or re.search(r"[,/ ]", c):
        return "в Корее"
    if c in ("Чеджу", "Чеджудо", "остров Чеджу"):
        return "на Чеджу"
    if c[-1].lower() in "аеёиоуыэюя":
        return "в " + c
    if c.endswith("ь"):
        return "в " + c[:-1] + "и"
    return "в " + c + "е"


def item_genre(item):
    find = lambda s: next((name for key, name in V_GENRES if key in s), "")
    title, text = (item.get("title") or "").lower(), (item.get("text") or item.get("desc") or "").lower()
    genre = find(title)                       # название точнее хэштегов: концерт с тегом #фестиваль — это концерт
    if genre == "Концерт" and "классик" in text:
        genre = "Классический концерт"
    return genre or find(text) or "Событие"


def video_info(item):
    """Текст для кадров ролика — из поста Telegram (строки 📅 🕐 📍 💰)."""
    raw = item.get("text") or item.get("desc") or ""
    lines = [l.strip() for l in strip_tags(raw.replace("\n", "<br>")).splitlines() if l.strip()]
    fact = lambda e: _clean_line(next((l for l in lines if l.startswith(e)), ""))
    title = _no_korean(_clean_line(strip_tags(item.get("title") or (lines[0] if lines else ""))))
    date = _no_korean(re.sub(r",?\s*20\d\d( года| г\.?)?", "", fact("📅")))
    tm = _no_korean(fact("🕐"))
    when = date + (f" · {tm}" if tm and len(tm) <= 22 else "")
    place = _no_korean(fact("📍"))
    price = _no_korean(re.sub(r"\s*\(.*$", "", fact("💰")))
    genre = item_genre(item)
    city = (item.get("city") or "").strip()
    one_day = re.fullmatch(r"\d{1,2} [а-яё]+", date)
    style = int(item.get("style", item.get("mid") or 0)) % len(V_STYLES)
    day, label = (f" {date}" if one_day else ""), (f"{genre} · {city}" if city else genre)
    hook, sub = f"Куда сходить {_city_in(city)}{day}?", label
    if style == 1:
        hook, sub = f"{genre} {_city_in(city)}{day}", title
    elif style == 2:
        hook = f"Планы на {date}?" if one_day else f"Что посмотреть {_city_in(city)}?"
    return {"hook": hook, "sub": sub, "style": style, "label": label, "title": title,
            "when": when, "place": place[:90], "price": price if len(price) <= 40 else ""}


def _wrap(draw, text, font, maxw):
    # короткие предлоги и «26 января» не отрываем от следующего слова (неразрывный пробел)
    text = re.sub(r"(?<![^\s«(])(в|во|на|и|с|со|к|о|у|до|по|от|за|из|В|На|С|К|О|У|До|По|От|За|Из) ", "\\1\u00a0", text)
    text = re.sub(r"(\d{1,2}) (?=[а-яё])", "\\1\u00a0", text)
    lines, cur = [], ""
    for w in text.split(" "):
        t = f"{cur} {w}".strip()
        if draw.textlength(t, font=font) <= maxw or not cur:
            cur = t
        else:
            lines.append(cur)
            cur = w
    if cur:
        lines.append(cur)
    return lines


def _fit(draw, text, weight, sizes, maxw, max_lines):
    """Подбираем размер шрифта, чтобы текст влез в max_lines строк; иначе — обрезаем с «…»."""
    for size in sizes:
        font = _font(weight, size)
        lines = _wrap(draw, text, font, maxw)
        if len(lines) <= max_lines:
            return font, lines
    lines = lines[:max_lines]
    last = lines[-1]
    while last and draw.textlength(last + "…", font=font) > maxw:
        last = last[:-1]
    lines[-1] = last.rstrip(" ,.;:–-") + "…"
    return font, lines


def _text_block(draw, y, lines, font, color, gap=10):
    """Рисует строки по центру начиная с y, возвращает y под последней строкой."""
    for l in lines:
        w = draw.textlength(l, font=font)
        draw.text(((VW - w) / 2, y), l, font=font, fill=color)
        y += font.size + gap
    return y


def _pill(draw, cx, y, text, font, bg, fg):
    w = draw.textlength(text, font=font)
    pad_x, pad_y = 34, 16
    draw.rounded_rectangle((cx - w / 2 - pad_x, y, cx + w / 2 + pad_x, y + font.size + 2 * pad_y),
                           radius=(font.size + 2 * pad_y) // 2, fill=bg)
    draw.text((cx - w / 2, y + pad_y - font.size * 0.08), text, font=font, fill=fg)
    return y + font.size + 2 * pad_y


def _layer_size(draw, blocks):
    return sum(len(lines) * (font.size + 10) + extra for font, lines, _, extra in blocks)


def render_video_frames(info, poster, write):
    """Рисует кадры ролика (RGB 1080×1920) и отдаёт их в write(bytes)."""
    Image, ImageDraw, _ = _pil
    maxw = VW - 2 * V_SIDE
    V_BG, V_ACCENT, V_ACCENT_TEXT, V_SOFT = V_STYLES[info["style"]]

    def framed_poster(max_h):                 # афиша целиком в белой рамке
        pw, ph = poster.size
        scale = min(860 / pw, max(max_h, 300) / ph, V_MAX_UPSCALE)
        pw2, ph2 = max(1, int(pw * scale)), max(1, int(ph * scale))
        fr = Image.new("RGB", (pw2 + 16, ph2 + 16), V_WHITE)
        fr.paste(poster.resize((pw2, ph2), Image.LANCZOS), (8, 8))
        return fr

    # кадр 1: заставка. Она же обложка в профиле, поэтому видна сразу, без появления из темноты
    hook = Image.new("RGB", (VW, VH), V_BG)
    d = ImageDraw.Draw(hook)
    _pill(d, VW / 2, V_TOP + 40, "К-Афиша · события в Корее", _font(600, 40), V_ACCENT, V_ACCENT_TEXT)
    with_poster = info["style"] != 0          # варианты 2 и 3 показывают афишу уже на заставке
    hf, hl = _fit(d, info["hook"], 800, (96, 88, 80, 72) if with_poster else (112, 100, 90, 80, 72), maxw,
                  3 if with_poster else 4)
    lf, ll = _fit(d, info["sub"], 500, (46, 42, 38) if with_poster else (54, 48, 42), maxw, 2)
    gap = 24 if with_poster else 50
    total = len(hl) * (hf.size + 14) + gap + len(ll) * (lf.size + 10)
    head = V_TOP + 40 + 72 + 40               # ниже плашки «К-Афиша»
    small = framed_poster(V_BOTTOM - head - total - 56) if with_poster else None
    if small:
        y = head + max(0, (V_BOTTOM - head - total - 40 - small.size[1]) // 2)
    else:
        y = (V_TOP + V_BOTTOM) / 2 - total / 2
    y = _text_block(d, y, hl, hf, V_WHITE, gap=14) + gap
    y = _text_block(d, y, ll, lf, V_SOFT)
    if small:
        hook.paste(small, ((VW - small.size[0]) // 2, int(y + 40)))

    # кадр 2: афиша и подписи
    base = Image.new("RGB", (VW, VH), V_BG)
    d = ImageDraw.Draw(base)
    top = _pill(d, VW / 2, V_TOP, info["label"], _font(600, 44), V_ACCENT, V_ACCENT_TEXT) + 36
    blocks = []
    tf, tl = _fit(d, info["title"], 800, (68, 62, 56, 50), maxw, 3)
    blocks.append((tf, tl, V_WHITE, 14))
    for key, size, lines_max in (("when", 46, 2), ("place", 40, 2), ("price", 40, 1)):
        if info.get(key):
            f, l = _fit(d, info[key], 500, (size, size - 4, size - 8), maxw, lines_max)
            blocks.append((f, l, V_SOFT, 6))
    cf = _font(700, 44)
    blocks.append((cf, ["Билеты — в Telegram @k_afiisha"], V_ACCENT, 0))
    text_h = _layer_size(d, blocks) + 30
    room_h = V_BOTTOM - text_h - top - 40
    framed = framed_poster(room_h)
    py = top + max(0, (V_BOTTOM - top - framed.size[1] - 40 - text_h) // 2)   # афиша и подписи — по центру
    pcx, pcy = VW / 2, py + framed.size[1] / 2
    text_layer = Image.new("RGBA", (VW, VH), (0, 0, 0, 0))
    td = ImageDraw.Draw(text_layer)
    y = py + framed.size[1] + 40
    for f, l, color, extra in blocks:
        y = _text_block(td, y, l, f, color) + extra

    def poster_frame(k):                      # k: 0..1 — плавное приближение афиши 92% → 100%
        s = 0.92 + 0.08 * (1 - (1 - k) ** 3)
        img = base.copy()
        fw, fh = int(framed.size[0] * s), int(framed.size[1] * s)
        img.paste(framed.resize((fw, fh), Image.BILINEAR), (int(pcx - fw / 2), int(pcy - fh / 2)))
        return img

    full = poster_frame(1).convert("RGBA")
    full.alpha_composite(text_layer)
    n_total = VFPS * BUFFER_VIDEO_SEC
    n_hook, n_fade = int(VFPS * V_HOOK_SEC), int(VFPS * V_FADE_SEC)
    n_anim = int(VFPS * 1.6)
    for i in range(n_total):
        if i < n_hook:
            fr = hook
        elif i < n_hook + n_fade:
            fr = Image.blend(hook, poster_frame(0), (i - n_hook + 1) / n_fade)
        else:
            j = i - n_hook - n_fade
            if j < n_anim:
                fr = poster_frame(j / n_anim).convert("RGBA")
                t = text_layer.copy()
                alpha = min(1.0, max(0.0, (j - 6) / 14))
                t.putalpha(t.getchannel("A").point(lambda a: int(a * alpha)))
                fr.alpha_composite(t)
                fr = fr.convert("RGB")
            else:
                fr = full.convert("RGB") if j == n_anim else fr
        write(fr.tobytes())


def best_poster(item):
    """У YES24 в анонсе до открытия продаж — превью 200×280; когда появляется страница билетов,
    там та же афиша крупнее (430×602). Берём её, если уже есть."""
    url = item.get("img") or ""
    m = re.search(r"NoticeMain\.aspx#id=(\d+)", item.get("text") or "")
    if "BoardNotice" in url and m:
        try:
            page = get_text("https://ticket.yes24.com/New/Notice/Ajax/axRead.aspx",
                            data={"bId": m.group(1), "genre": "", "province": "", "order": "1"},
                            headers={"Referer": "https://ticket.yes24.com/New/Notice/NoticeMain.aspx",
                                     "X-Requested-With": "XMLHttpRequest"})
            big = re.search(r"//tkfile\.yes24\.com/upload2/PerfBlog/[^\"'\s]+\.(?:jpe?g|png|gif)", page, re.I)
            if big:
                return "https:" + big.group(0)
        except Exception as e:
            log("TikTok: крупная афиша YES24 не найдена:", str(e)[:120])
    return url


def poster_video(item, music=None):
    """Ролик 1080×1920 по оформлению выше, с фоновой музыкой (если трек не скачался — с тишиной).
    Если нарисовать кадры не вышло — простой ролик: афиша по центру на тёмном фоне.
    Возвращает (байты mp4, трек или None) либо None (нет ffmpeg)."""
    ff = _ffmpeg()
    if not ff:
        return None
    raw, _, _ = http(best_poster(item), timeout=40, max_bytes=25_000_000)
    with tempfile.TemporaryDirectory() as d:
        src, out, mp3 = os.path.join(d, "poster"), os.path.join(d, "poster.mp4"), os.path.join(d, "music.mp3")
        with open(src, "wb") as f:
            f.write(raw)
        if music:
            try:
                audio, _, _ = http(MUSIC_URL.format(urllib.parse.quote(music)), timeout=60, max_bytes=30_000_000)
                if len(audio) < 100_000:
                    raise RuntimeError("слишком маленький файл")
                with open(mp3, "wb") as f:
                    f.write(audio)
            except Exception as e:
                log(f"TikTok: музыка «{music}» не скачалась: {str(e)[:150]} — ролик будет без звука")
                music = None
        sec = BUFFER_VIDEO_SEC
        audio_in = (["-ss", "8", "-i", mp3] if music else ["-f", "lavfi", "-i", "anullsrc=r=44100:cl=stereo"])
        audio_out = ["-af", f"afade=t=in:d=0.7,afade=t=out:st={sec - 1.5}:d=1.5", "-map", "0:v", "-map", "1:a",
                     "-c:a", "aac", "-b:a", "128k", "-shortest", "-movflags", "+faststart"]
        pil = _pillow()
        if pil:
            try:
                Image = pil[0]
                poster = Image.open(io.BytesIO(raw))
                poster.load()
                poster = poster.convert("RGB")
                info = video_info(item)
                cmd = [ff, "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24",
                       "-s", f"{VW}x{VH}", "-r", str(VFPS), "-i", "-", *audio_in, "-t", str(sec),
                       "-c:v", "libx264", "-preset", "veryfast", "-crf", "21", "-pix_fmt", "yuv420p",
                       *audio_out, out]
                p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                try:
                    render_video_frames(info, poster, p.stdin.write)
                finally:
                    p.stdin.close()
                err = p.stderr.read().decode(errors="replace")
                if p.wait(timeout=180) or not os.path.exists(out):
                    raise RuntimeError("ffmpeg: " + err[-200:])
                log(f"TikTok: ролик оформлен — «{info['hook']}» / {info['label']} / афиша {poster.size[0]}×{poster.size[1]}")
                with open(out, "rb") as f:
                    return f.read(), music
            except Exception as e:
                log(f"TikTok: оформленный ролик не получился ({str(e)[:200]}) — делаю простой")
        cmd = [ff, "-y", "-loglevel", "error", "-loop", "1", "-i", src, *audio_in, "-t", str(sec),
               "-vf", "scale=1080:1920:force_original_aspect_ratio=decrease:flags=lanczos,"
                      "pad=1080:1920:(ow-iw)/2:(oh-ih)/2:color=0x111111,setsar=1,fps=30,format=yuv420p",
               "-af", f"afade=t=in:d=0.7,afade=t=out:st={sec - 1.5}:d=1.5",
               "-map", "0:v", "-map", "1:a",
               "-c:v", "libx264", "-preset", "veryfast", "-tune", "stillimage", "-crf", "22",
               "-c:a", "aac", "-b:a", "128k", "-shortest", "-movflags", "+faststart", out]
        p = subprocess.run(cmd, timeout=180, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode or not os.path.exists(out):
            raise RuntimeError("ffmpeg: " + p.stderr.decode(errors="replace")[-200:])
        with open(out, "rb") as f:
            return f.read(), music


def buf_post(org, channel, item):
    """Публикация в TikTok через Buffer: сначала видео из афиши, если не вышло — фото."""
    if item.get("desc"):                                   # повтор поста, который Buffer не смог выложить
        title, desc = item.get("title", ""), item["desc"]
    else:
        title, desc = tiktok_caption(item)
    if BUFFER_VIDEO and not item.get("photo"):
        try:
            made = poster_video(item, pick_music(item))
        except Exception as e:
            log(f"TikTok: видео из афиши {item['mid']} не получилось: {str(e)[:200]}")
            made = None
        if made:
            video, music = made
            log(f"TikTok: ролик к посту {item['mid']} готов, музыка: {music or 'нет'}")
            aid = buf_upload_bytes(org, video, "poster.mp4")
            desc = "\n".join(l for l in desc.split("\n") if "incompetech.com" not in l).rstrip()
            text = (f"{title}\n\n{desc}" if title and title not in desc else desc)
            credit = ("\n\n" + music_credit(music)) if music else ""
            if len(text) + len(credit) > 2200:             # с видео TikTok принимает до 2200 знаков
                text = text[:2199 - len(credit)] + "…"
            text += credit
            data = _buf_gql(
                "mutation($input: CreatePostInput!) { createPost(input: $input) { "
                "... on PostActionSuccess { post { id status } } ... on MutationError { message } } }",
                {"input": {"text": text, "channelId": channel, "schedulingType": "automatic", "mode": "shareNow",
                           "needsApproval": False, "assets": [{"video": {"id": aid}}],
                           "metadata": {"tiktok": {"isAiGenerated": False, "isBrandedContent": False,
                                                   "isBrandOrganic": False}}}})
            res = data.get("createPost") or {}
            if (res.get("post") or {}).get("id"):
                return title or text[:60], res["post"]["id"]
            raise RuntimeError("Buffer не принял видео: " + str(res.get("message") or res)[:250])
    imgs = []
    if _tt_image_ready(tiktok_image_url(item["mid"])):      # копия с сайта (JPEG ≤1080p) — надёжнее
        imgs.append(tiktok_image_url(item["mid"]))
    if item.get("img") and item["img"] not in imgs:
        imgs.append(item["img"])                           # иначе — официальная афиша по исходной ссылке
    last = None
    for u in imgs:
        try:
            aid = buf_upload(org, u)
            break
        except Exception as e:
            last = e
    else:
        raise last or RuntimeError("нет картинки")
    if not title:
        title = desc.strip().split("\n")[0][:89]
    data = _buf_gql(
        "mutation($input: CreatePostInput!) { createPost(input: $input) { "
        "... on PostActionSuccess { post { id status } } ... on MutationError { message } } }",
        {"input": {"text": desc, "channelId": channel, "schedulingType": "automatic", "mode": "shareNow",
                   "needsApproval": False, "assets": [{"image": {"id": aid}}],
                   "metadata": {"tiktok": {"title": title, "isAiGenerated": False,
                                           "isBrandedContent": False, "isBrandOrganic": False}}}})
    res = data.get("createPost") or {}
    if (res.get("post") or {}).get("id"):
        return title, res["post"]["id"]
    raise RuntimeError("Buffer не принял пост: " + str(res.get("message") or res)[:250])


def buf_check(st, q, now):
    """Buffer принимает пост сразу, а в TikTok выкладывает позже — и может не выложить.
    Проверяем недавние посты: не вышедший — удаляем из Buffer (освобождаем место) и ставим в очередь заново."""
    t = st["tiktok"]
    todo = [x for x in t.get("sent", []) if x.get("mode") == "buffer" and not x.get("ok") and x.get("id")
            and (parse_dt(x.get("at")) or now) > now - timedelta(days=3)][-6:]
    for x in todo:
        try:
            p = _buf_gql("query { post(input: {id: %s}) { id status text assets { source } } }"
                         % json.dumps(x["id"])).get("post")
        except Exception as e:
            if "NOT_FOUND" in str(e):
                x["ok"] = "gone"
            else:
                log(f"TikTok (Buffer): статус поста {x['mid']} не узнать: {str(e)[:200]}")
            continue
        status = str((p or {}).get("status", "")).lower()
        if status == "sent":
            x["ok"] = True
            log(f"TikTok (Buffer): пост {x['mid']} вышел в TikTok")
        elif status in ("error", "failed"):
            src = next((a.get("source") for a in (p.get("assets") or []) if a.get("source")), "")
            x["mode"] = "buffer-error"
            log(f"TikTok (Buffer): пост {x['mid']} не вышел в TikTok — отправлю заново")
            try:
                _buf_gql("mutation { deletePost(input: {id: %s}) { __typename } }" % json.dumps(x["id"]))
            except Exception as e:
                log("TikTok (Buffer): старый пост не удалён:", str(e)[:150])
            if src and p.get("text") and x.get("redo", 0) < 2 and not any(y["mid"] == x["mid"] for y in q):
                q.insert(0, {"mid": x["mid"], "title": "", "desc": p["text"], "img": src,
                             "at": now.isoformat(timespec="seconds"), "redo": x.get("redo", 0) + 1})


def pick_tiktok(q, last_genre, now):
    """Из накопившихся афиш — самая интересная: повтор невышедшего, потом популярное, потом жанр,
    отличный от прошлого ролика, потом оценка бота и свежесть."""
    return max(q, key=lambda x: (bool(x.get("redo")), bool(x.get("hot")), item_genre(x) != last_genre,
                                 float(x.get("score") or 0), str(x.get("at", ""))))


def run_buffer(st, q, now):
    t = st["tiktok"]
    if BUFFER_QUIET[0] <= now.hour < BUFFER_QUIET[1]:
        return
    pause = parse_dt(t.get("pause_until"))
    if pause and pause > now:
        log(f"TikTok: пауза до {t['pause_until']}, в очереди {len(q)}")
        return
    sent = [x for x in t.get("sent", []) if x.get("mode") == "buffer"]
    last = max((parse_dt(x["at"]) for x in sent if parse_dt(x.get("at"))), default=None)
    if last and now - last < timedelta(minutes=BUFFER_GAP_MIN):
        return
    if sum(1 for x in sent if str(x.get("at", ""))[:10] == now.date().isoformat()) >= BUFFER_DAY_MAX:
        log(f"TikTok: сегодня уже {BUFFER_DAY_MAX} поста, в очереди {len(q)}")
        return
    item = pick_tiktok(q, sent[-1].get("genre") if sent else None, now)
    item["style"] = (int(sent[-1].get("style", -1)) + 1) % len(V_STYLES) if sent else 0
    try:
        org, channel = buf_channel(st)
        title, pid = buf_post(org, channel, item)
    except Exception as e:
        msg = str(e)
        log(f"TikTok (Buffer): пост {item['mid']} не отправлен: {msg[:300]}")
        if re.search(r"UNAUTHORIZED|FORBIDDEN|HTTP 401|HTTP 403", msg):
            tt_warn_owner(st, "Buffer не принимает ключ BUFFER_API_KEY — создайте новый и замените секрет в GitHub.")
            t["pause_until"] = (now + timedelta(hours=6)).isoformat(timespec="seconds")
        elif re.search(r"RATE_LIMIT|Limit|limit|429", msg):
            t["pause_until"] = (now + timedelta(hours=3)).isoformat(timespec="seconds")
        elif "не подключён TikTok" in msg:
            t.get("buffer", {}).clear()
            tt_warn_owner(st, "В Buffer отключился TikTok — подключите @kafisha39 заново (Buffer → Channels).")
            t["pause_until"] = (now + timedelta(hours=6)).isoformat(timespec="seconds")
        else:
            item["tries"] = item.get("tries", 0) + 1
            t.get("buffer", {}).pop("channel", None)      # вдруг канал переподключили — найдём заново
        return
    q.remove(item)
    t.setdefault("sent", []).append({"mid": item["mid"], "at": now.isoformat(timespec="seconds"),
                                     "mode": "buffer", "id": pid, "redo": item.get("redo", 0),
                                     "genre": item_genre(item), "style": item["style"]})
    del t["sent"][:-300]
    t["warned"] = False
    log(f"TikTok (Buffer): отправлено в Buffer — пост {item['mid']} «{title[:50]}», в очереди ещё {len(q)}")


def _tt_key():
    return hashlib.sha256(("k-afisha-tiktok|" + TIKTOK_CLIENT_SECRET).encode()).digest()


def _tt_stream(key, nonce, n):
    out, i = b"", 0
    while len(out) < n:
        out += hmac.new(key, nonce + i.to_bytes(4, "big"), hashlib.sha256).digest()
        i += 1
    return out[:n]


def tt_seal(obj):
    """Ключи TikTok хранятся в публичном seen.json только в зашифрованном виде
    (ключ шифра выводится из секрета TIKTOK_CLIENT_SECRET, которого в репозитории нет)."""
    key, nonce = _tt_key(), os.urandom(16)
    data = json.dumps(obj).encode()
    ct = bytes(a ^ b for a, b in zip(data, _tt_stream(key, nonce, len(data))))
    tag = hmac.new(key, nonce + ct, hashlib.sha256).digest()[:16]
    return base64.b64encode(nonce + tag + ct).decode()


def tt_unseal(s):
    try:
        raw = base64.b64decode(s or "")
        nonce, tag, ct = raw[:16], raw[16:32], raw[32:]
        key = _tt_key()
        if len(raw) < 33 or not hmac.compare_digest(tag, hmac.new(key, nonce + ct, hashlib.sha256).digest()[:16]):
            return None
        return json.loads(bytes(a ^ b for a, b in zip(ct, _tt_stream(key, nonce, len(ct)))).decode())
    except Exception:
        return None


def _tt_call(path, payload=None, token=None, form=None):
    """Запрос к API TikTok. Возвращает ответ (dict) и при ошибках HTTP — тело ошибки."""
    if form is not None:
        body, ctype = urllib.parse.urlencode(form).encode(), "application/x-www-form-urlencoded"
    else:
        body, ctype = json.dumps(payload or {}).encode(), "application/json; charset=UTF-8"
    h = {"Content-Type": ctype}
    if token:
        h["Authorization"] = "Bearer " + token
    req = urllib.request.Request(TIKTOK_API + path, data=body, headers=h)
    try:
        with urllib.request.urlopen(req, timeout=40) as r:
            return json.loads(r.read().decode() or "{}")
    except urllib.error.HTTPError as e:
        try:
            return json.loads(e.read().decode() or "{}")
        except ValueError:
            return {"error": {"code": f"http_{e.code}", "message": ""}}


def _tt_err(res):
    err = res.get("error")
    if isinstance(err, dict):
        return err.get("code", ""), err.get("message", "")
    return (err or ""), res.get("error_description", "")


def tt_auth_url():
    return ("https://www.tiktok.com/v2/auth/authorize/?" + urllib.parse.urlencode(
        {"client_key": TIKTOK_CLIENT_KEY, "scope": TIKTOK_SCOPES, "response_type": "code",
         "redirect_uri": TIKTOK_REDIRECT, "state": "kafisha"}))


def _tt_store(st, res):
    now = time.time()
    st.setdefault("tiktok", {})["auth"] = tt_seal({
        "access": res["access_token"], "access_exp": now + int(res.get("expires_in", 7200)),
        "refresh": res["refresh_token"], "refresh_exp": now + int(res.get("refresh_expires_in", 0)),
        "open_id": res.get("open_id", ""), "scope": res.get("scope", "")})
    st["tiktok"]["warned"] = False
    save_state(st)        # токен при продлении меняется — сохраняем сразу


def tt_exchange(st, code):
    res = _tt_call("oauth/token/", form={
        "client_key": TIKTOK_CLIENT_KEY, "client_secret": TIKTOK_CLIENT_SECRET,
        "code": urllib.parse.unquote(code.strip()), "grant_type": "authorization_code",
        "redirect_uri": TIKTOK_REDIRECT})
    if not res.get("access_token"):
        log("TikTok: вход не удался:", _tt_err(res))
        return False
    _tt_store(st, res)
    log(f"TikTok: аккаунт подключён, разрешения: {res.get('scope', '')}")
    return True


def tt_token(st):
    """Действующий ключ доступа (живёт 2 часа); при необходимости продлевает."""
    a = tt_unseal(st.get("tiktok", {}).get("auth"))
    if not a:
        return None
    if a.get("access_exp", 0) - 300 > time.time():
        return a["access"]
    res = _tt_call("oauth/token/", form={
        "client_key": TIKTOK_CLIENT_KEY, "client_secret": TIKTOK_CLIENT_SECRET,
        "grant_type": "refresh_token", "refresh_token": a["refresh"]})
    if res.get("access_token"):
        _tt_store(st, res)
        return res["access_token"]
    code, msg = _tt_err(res)
    log("TikTok: ключ не продлился:", code, msg[:150])
    if code in ("invalid_grant", "invalid_request", "access_token_invalid"):
        st["tiktok"]["auth"] = None          # нужно заново войти в TikTok
        tt_warn_owner(st, "TikTok отключился: нужно заново разрешить боту доступ к аккаунту.")
    return None


def tt_warn_owner(st, text):
    t = st.setdefault("tiktok", {})
    if t.get("warned"):
        return
    try:
        tg("sendMessage", {"chat_id": owner_id(), "text": "⚠️ " + text})
        t["warned"] = True
    except Exception as e:
        log("TikTok: владельцу не сообщить:", str(e)[:150])


def tiktok_enqueue(st, mid, title, text, img, city, hot=False, score=0, end=""):
    if not tiktok_on() or not mid or not img:
        return
    q = st.setdefault("tiktok", {}).setdefault("queue", [])
    if any(x["mid"] == mid for x in q):
        return
    q.append({"mid": mid, "title": title, "text": text, "img": img, "city": city,
              "hot": bool(hot), "score": round(float(score or 0), 1), "end": end, "at": now_kst().isoformat(timespec="seconds")})


def tiktok_caption(item):
    """Заголовок (≤90) и описание (≤4000) поста TikTok из текста поста Telegram: без ссылок
    (в TikTok они не кликаются), без подсказки про навигатор и черты; в конце — куда идти за билетами."""
    keep = []
    for l in strip_tags((item.get("text") or "").replace("\n", "<br>")).splitlines():
        s = l.strip()
        if not s or s.startswith(("🧭", "🔗")) or SEPARATOR in s or s == strip_tags(FINISHED_MARK):
            continue
        keep.append(s)
    tags = keep.pop() if keep and keep[-1].startswith("#") else ""
    city = item.get("city", "")
    title = short_title(strip_tags(item.get("title", "")))
    title = (f"{city}: {title}" if city and city not in title else title)
    if tg_len(title) > 90:
        title = title[:86] + "…"
    extra = " ".join(t for t in TIKTOK_TAGS.split() if t not in tags.split())
    desc = ("\n".join(keep) + "\n\n🎟 Билеты, точный адрес и все события в Корее — в Telegram-канале "
            "@k_afiisha (ссылка в профиле)\n\n" + (tags + " " + extra).strip())
    return title, desc[:3900]


def tiktok_image_url(mid):
    return f"{SITE_URL}/tt/{mid}.jpg"


def _tt_image_ready(url):
    try:
        raw, _, final = http(url, timeout=15, max_bytes=50_000)
        return raw[:2] == b"\xff\xd8" and final.rstrip("/") == url.rstrip("/")
    except Exception:
        return False


def run_tiktok(st):
    if not tiktok_on():
        return
    t = st.setdefault("tiktok", {})
    q = t.setdefault("queue", [])
    now = now_kst()
    cutoff = now - timedelta(days=TIKTOK_QUEUE_DAYS)
    before = len(q)
    today = now.date().isoformat()
    q[:] = [x for x in q if (parse_dt(x.get("at")) or now) >= cutoff and x.get("tries", 0) < 3
            and not (re.fullmatch(r"\d{4}-\d{2}-\d{2}", x.get("end") or "") and x["end"] < today)]   # уже прошло
    if len(q) < before:
        log(f"TikTok: из очереди убрано устаревших: {before - len(q)}")
    if BUFFER_API_KEY:
        try:
            buf_check(st, q, now)
        except Exception as e:
            log("TikTok (Buffer): проверка постов не удалась:", str(e)[:200])
        if q:
            run_buffer(st, q, now)
        return
    if not q:
        return
    if not t.get("auth"):
        log(f"TikTok: аккаунт не подключён (режим tiktok-auth), в очереди {len(q)}")
        return
    pause = parse_dt(t.get("pause_until"))
    if pause and pause > now:
        log(f"TikTok: пауза до {t['pause_until']}, в очереди {len(q)}")
        return
    ready = [x for x in q if _tt_image_ready(tiktok_image_url(x["mid"]))][:TIKTOK_PER_RUN]
    if not ready:
        log(f"TikTok: в очереди {len(q)}, картинки ещё не на сайте")
        return
    token = tt_token(st)
    if not token:
        return
    info = _tt_call("post/publish/creator_info/query/", {}, token=token)
    code, msg = _tt_err(info)
    if code not in ("", "ok"):
        log("TikTok: аккаунт сейчас не может публиковать:", code, msg[:150])
        if code == "access_token_invalid":
            a = tt_unseal(t.get("auth")) or {}
            if a:
                a["access_exp"] = 0
                t["auth"] = tt_seal(a)
        return
    options = (info.get("data") or {}).get("privacy_level_options") or []
    privacy = "PUBLIC_TO_EVERYONE" if "PUBLIC_TO_EVERYONE" in options else (options[0] if options else "SELF_ONLY")
    for n, item in enumerate(ready):
        if n:
            time.sleep(12)
        title, desc = tiktok_caption(item)
        drafts = (parse_dt(t.get("drafts_until")) or now) > now
        for attempt in range(2):
            mode = "MEDIA_UPLOAD" if drafts else "DIRECT_POST"
            post_info = {"title": title, "description": desc}
            if mode == "DIRECT_POST":
                post_info.update({"privacy_level": privacy, "disable_comment": False,
                                  "auto_add_music": TIKTOK_MUSIC})
            res = _tt_call("post/publish/content/init/", {
                "media_type": "PHOTO", "post_mode": mode, "post_info": post_info,
                "source_info": {"source": "PULL_FROM_URL", "photo_cover_index": 0,
                                "photo_images": [tiktok_image_url(item["mid"])]}}, token=token)
            code, msg = _tt_err(res)
            if code == "unaudited_client_can_only_post_to_private_accounts" and not drafts:
                log("TikTok: приложение ещё без аудита — прямые посты запрещены, отправляю в черновики")
                t["drafts_until"] = (now + timedelta(days=TIKTOK_DRAFT_DAYS)).isoformat(timespec="seconds")
                drafts = True
                continue
            break
        if code in ("", "ok"):
            q.remove(item)
            t.setdefault("sent", []).append({"mid": item["mid"], "at": now.isoformat(timespec="seconds"),
                                             "mode": mode, "id": (res.get("data") or {}).get("publish_id", "")})
            del t["sent"][:-300]
            log(f"TikTok: {'черновик отправлен' if mode == 'MEDIA_UPLOAD' else 'опубликовано'} — "
                f"пост {item['mid']} «{title[:50]}»")
            continue
        log(f"TikTok: пост {item['mid']} не отправлен: {code} {msg[:150]}")
        if code in ("spam_risk_too_many_posts", "spam_risk_too_many_pending_share", "reached_active_user_cap",
                    "url_ownership_unverified", "spam_risk_user_banned_from_posting"):
            t["pause_until"] = (now + timedelta(hours=6)).isoformat(timespec="seconds")
            if code == "url_ownership_unverified":
                tt_warn_owner(st, "TikTok: сайт k-afisha.github.io не подтверждён в приложении TikTok.")
            break
        if code in ("rate_limit_exceeded", "internal_error", "access_token_invalid") or code.startswith("http_5"):
            break
        item["tries"] = item.get("tries", 0) + 1


def main():
    global _ST
    st = load_state()
    today = pt_day()
    st["ai_exhausted"] = {m: d for m, d in st.get("ai_exhausted", {}).items() if d == today}
    _ST = st
    log(f"Режим: {MODE}")
    if MODE == "seasonal":
        run_seasonal(st)
    elif MODE == "guide":
        post_guide(st)
    elif MODE == "site":
        build_site(st)
    elif MODE == "report":                      # проверка отчёта владельцу: отправить сейчас
        track_subscribers(st)
        weekly_report(st, force=True)
    elif MODE == "kakao":                       # проверка ключа Kakao: только поиск, без публикаций
        log("Ключ Kakao " + ("подключён" if KAKAO_REST_KEY else "НЕ подключён"))
        for v, city in (("3·15아트홀 대극장", "Чханвон"), ("세종문화회관 대극장", "Сеул"),
                        ("예스24 라이브홀", "Сеул"), ("블루스퀘어 신한카드홀", "Сеул"),
                        ("드림씨어터", "Пусан"), ("성신여대 운정그린캠퍼스 대강당", "Сеул")):
            log(f"{v} ({city}) → {kakao_lookup(v, SIDO_RU.get(city))}")
    elif MODE == "tiktok-auth":                 # ссылка, по которой владелец разрешает боту доступ к TikTok
        log("TikTok: откройте ссылку и разрешите доступ:\n" + tt_auth_url() if tiktok_on()
            else "TikTok: нет секретов TIKTOK_CLIENT_KEY / TIKTOK_CLIENT_SECRET")
    elif MODE.startswith("tiktok-code:"):       # код со страницы k-afisha.github.io/tiktok/
        if tiktok_on():
            tt_exchange(st, MODE.split(":", 1)[1])
    elif MODE == "buffer":                      # проверка ключа Buffer и канала TikTok, без публикаций
        if not BUFFER_API_KEY:
            log("Buffer: нет секрета BUFFER_API_KEY")
        else:
            st.setdefault("tiktok", {}).pop("buffer", None)
            try:
                buf_channel(st)
                log(f"Buffer: всё в порядке, в очереди TikTok {len(st['tiktok'].get('queue', []))}")
            except Exception as e:
                log("Buffer: ошибка:", str(e)[:300])
    elif MODE == "video-test":                  # пробные ролики для TikTok в docs/tt/preview-*.mp4, без публикации
        q = [dict(x) for x in st.get("tiktok", {}).get("queue", [])] or [e for e in site_load() if e.get("img")][-3:]
        for n, item in enumerate(q[-3:]):                # по одному на каждый вариант оформления
            item["style"] = n
            try:
                made = poster_video(item, pick_music(item))
                if made:
                    os.makedirs(os.path.join("docs", "tt"), exist_ok=True)
                    with open(os.path.join("docs", "tt", f"preview-{item['mid']}.mp4"), "wb") as f:
                        f.write(made[0])
                    log(f"Пробный ролик {item['mid']}: {len(made[0]) // 1024} КБ, музыка {made[1]}")
                else:
                    log("Пробный ролик: нет ffmpeg")
            except Exception as e:
                log(f"Пробный ролик {item.get('mid')}: ошибка {str(e)[:300]}")
    elif MODE == "tiktok":                      # только очередь TikTok, без поиска событий
        run_tiktok(st)
    else:
        for name, fn in (("Пометка завершившихся", mark_finished), ("Напоминания о продажах", remind_sales),
                         ("Подборка недели", weekly_digest), ("Подписчики", track_subscribers),
                         ("Отчёт владельцу", weekly_report)):
            try:
                fn(st)
            except Exception as e:
                log(f"{name} не удалась:", str(e)[:200])
        save_state(st)
        run_events(st)
        try:
            build_site(st)
        except Exception as e:
            log("Сайт не обновлён:", str(e)[:200])
        try:
            run_tiktok(st)
        except Exception as e:
            log("TikTok: ошибка:", str(e)[:200])
    save_state(st)


if __name__ == "__main__":
    main()
