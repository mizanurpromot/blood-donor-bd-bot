"""Blood Donor BD Telegram bot (Bangla).

64 districts in 8 divisions: each user selects their own district.
A blood request can be sent to that district only, to the whole
division, or to all of Bangladesh (requester's choice), and only
activated users in the chosen scope are notified. Donor registration
and donor search by district + blood group, with division fallback
when the district has no donor of that group. Token from BOT_TOKEN
env only — never hard-code it.
"""
import asyncio
import glob
import hashlib
import hmac
import io
import re
import json
import os
import secrets
import time
import sqlite3
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from email.utils import parsedate_to_datetime
import sys
import traceback
from datetime import datetime, timedelta, timezone

from telegram import (BotCommand, InlineKeyboardButton, InlineKeyboardMarkup,
                      KeyboardButton, ReplyKeyboardMarkup, Update)
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler,
                          ContextTypes, MessageHandler, filters)

BOT_TOKEN = os.environ.get("BOT_TOKEN", "").strip()
ADMIN_IDS = {int(x) for x in os.environ.get("ADMIN_IDS", "").split(",")
             if x.strip().isdigit()}
DB_PATH = os.environ.get("DATABASE_PATH", "bot.db")
DEFAULT_JOIN_LINKS = ("Blood Donor BD Group|https://t.me/blooddonorbdgroup,"
                      "Blood Donor BD Channel|https://t.me/blooddonorbdchannel")
GROUP_URL = "https://t.me/blooddonorbdgroup"
CHANNEL_URL = "https://t.me/blooddonorbdchannel"
BOT_URL = "https://t.me/blooddonorbd_bot"
# Set these env vars when the public website / Facebook page go live;
# empty = button hidden (no dead placeholder links shown to users).
WEBSITE_URL = os.environ.get("WEBSITE_URL", "").strip()
FACEBOOK_PAGE_URL = os.environ.get("FACEBOOK_PAGE_URL", "").strip()
FACEBOOK_GROUP_URL = os.environ.get("FACEBOOK_GROUP_URL", "").strip()
# Auto-post destinations (bot must be admin in both — it is).
AUTO_POST_CHANNEL = os.environ.get(
    "AUTO_POST_CHANNEL", "@blooddonorbdchannel").strip()
AUTO_POST_GROUP = os.environ.get(
    "AUTO_POST_GROUP", "@blooddonorbdgroup").strip()
# Optional: future Facebook Page automation webhook. When set, every
# auto-post text is POSTed there as JSON {"kind", "text"}. Unset = off.
# (No Facebook group scraping — posts only flow outward.)
FB_POST_WEBHOOK_URL = os.environ.get("FB_POST_WEBHOOK_URL", "").strip()
FB_PAGE_ID = os.environ.get("FB_PAGE_ID", "61598242071485").strip()
FB_PAGE_ACCESS_TOKEN = os.environ.get("FB_PAGE_ACCESS_TOKEN", "").strip()
# Cross-post automation (see parse_blood_post / on_group_message /
# /fb-webhook below). TG_GROUP_ID: numeric -100... id or @username of
# the Telegram group whose member posts get cross-posted; defaults to
# the auto-post group. Bot must be group admin with privacy mode OFF
# (BotFather /setprivacy) or Telegram hides ordinary group messages.
TG_GROUP_ID = os.environ.get("TG_GROUP_ID", "").strip() or AUTO_POST_GROUP
# Facebook Page webhook: verify token + app secret from Meta app
# dashboard (env only, never chat). Empty verify token = webhook off.
FB_WEBHOOK_VERIFY_TOKEN = os.environ.get(
    "FB_WEBHOOK_VERIFY_TOKEN", "").strip()
FB_APP_SECRET = os.environ.get("FB_APP_SECRET", "").strip()
# Marker stamped on every auto-post; inbound posts carrying it (plus
# the bot link) are our own echoes and are ignored (loop prevention).
CROSS_POST_MARKER = "🩸 Blood Donor BD"

# All 64 districts of Bangladesh (grouped by division).
DISTRICTS = [
    # ঢাকা বিভাগ (13)
    "ঢাকা", "ফরিদপুর", "গাজীপুর", "গোপালগঞ্জ", "কিশোরগঞ্জ", "মাদারীপুর",
    "মানিকগঞ্জ", "মুন্সীগঞ্জ", "নারায়ণগঞ্জ", "নরসিংদী", "রাজবাড়ী",
    "শরীয়তপুর", "টাঙ্গাইল",
    # চট্টগ্রাম বিভাগ (11)
    "বান্দরবান", "ব্রাহ্মণবাড়িয়া", "চাঁদপুর", "চট্টগ্রাম", "কুমিল্লা",
    "কক্সবাজার", "ফেনী", "খাগড়াছড়ি", "লক্ষ্মীপুর", "নোয়াখালী", "রাঙ্গামাটি",
    # খুলনা বিভাগ (10)
    "বাগেরহাট", "চুয়াডাঙ্গা", "যশোর", "ঝিনাইদহ", "খুলনা", "কুষ্টিয়া",
    "মাগুরা", "মেহেরপুর", "নড়াইল", "সাতক্ষীরা",
    # রাজশাহী বিভাগ (8)
    "বগুড়া", "জয়পুরহাট", "নওগাঁ", "নাটোর", "চাঁপাইনবাবগঞ্জ", "পাবনা",
    "রাজশাহী", "সিরাজগঞ্জ",
    # বরিশাল বিভাগ (6)
    "বরগুনা", "বরিশাল", "ভোলা", "ঝালকাঠি", "পটুয়াখালী", "পিরোজপুর",
    # সিলেট বিভাগ (4)
    "হবিগঞ্জ", "মৌলভীবাজার", "সুনামগঞ্জ", "সিলেট",
    # রংপুর বিভাগ (8)
    "দিনাজপুর", "গাইবান্ধা", "কুড়িগ্রাম", "লালমনিরহাট", "নীলফামারী",
    "পঞ্চগড়", "রংপুর", "ঠাকুরগাঁও",
    # ময়মনসিংহ বিভাগ (4)
    "জামালপুর", "ময়মনসিংহ", "নেত্রকোণা", "শেরপুর",
]
assert len(DISTRICTS) == 64, len(DISTRICTS)

# 8 divisions -> their districts (same order as DISTRICTS above).
DIVISIONS = {
    "ঢাকা": DISTRICTS[0:13],
    "চট্টগ্রাম": DISTRICTS[13:24],
    "খুলনা": DISTRICTS[24:34],
    "রাজশাহী": DISTRICTS[34:42],
    "বরিশাল": DISTRICTS[42:48],
    "সিলেট": DISTRICTS[48:52],
    "রংপুর": DISTRICTS[52:60],
    "ময়মনসিংহ": DISTRICTS[60:64],
}
DIVISION_NAMES = list(DIVISIONS)
DISTRICT_DIVISION = {d: div for div, ds in DIVISIONS.items() for d in ds}
assert len(DIVISIONS) == 8
assert sorted(DISTRICT_DIVISION) == sorted(DISTRICTS)


def division_of(district):
    return DISTRICT_DIVISION.get(district)


def scope_label(scope, district):
    if scope == "all":
        return "সারা বাংলাদেশ"
    if scope == "division":
        return f"{district} জেলা + পুরো {division_of(district)} বিভাগ"
    return f"শুধু {district} জেলা"  # old requests only


def recipient_label(recipient_district, district):
    """Label a notification by how it relates to the recipient."""
    if recipient_district == district:
        return f"📍 তোমার জেলার request ({district})"
    if division_of(recipient_district) == division_of(district):
        return (f"🗺️ তোমার বিভাগের request "
                f"({district} জেলা, {division_of(district)} বিভাগ)")
    return f"🌍 সারা বাংলাদেশের request ({district} জেলা)"

BLOOD_GROUPS = ["A+", "A-", "B+", "B-", "O+", "O-", "AB+", "AB-"]
PAGE_SIZE = 12
ELIGIBLE_GAP_DAYS = 90
REQUEST_EXPIRY_HOURS = 48


def db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    with db() as c:
        c.execute("""CREATE TABLE IF NOT EXISTS users(
            user_id INTEGER PRIMARY KEY, name TEXT, username TEXT,
            district TEXT, blood_group TEXT, phone TEXT,
            is_donor INTEGER DEFAULT 0, activated INTEGER DEFAULT 0,
            created TEXT, last_donation TEXT, referred_by INTEGER,
            referrals INTEGER DEFAULT 0, full_name TEXT, gmail TEXT,
            whatsapp TEXT, telegram_contact TEXT, address TEXT,
            availability TEXT, facebook TEXT, upazila TEXT, union_name TEXT)""")
        c.execute("""CREATE TABLE IF NOT EXISTS news(
            link TEXT PRIMARY KEY, title TEXT, published TEXT,
            fetched TEXT)""")
        # Scoped cache: same link may belong to district/division/all.
        c.execute("""CREATE TABLE IF NOT EXISTS news_items(
            link TEXT, scope TEXT, title TEXT, published TEXT,
            fetched TEXT, PRIMARY KEY(link, scope))""")
        c.execute("""INSERT OR IGNORE INTO news_items
            (link,scope,title,published,fetched)
            SELECT link,'all',title,published,fetched FROM news""")
        c.execute("""CREATE TABLE IF NOT EXISTS requests(
            id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER,
            district TEXT, blood_group TEXT, details TEXT, created TEXT,
            emergency INTEGER DEFAULT 0, scope TEXT DEFAULT 'district',
            division TEXT)""")
        # Cross-post dedupe: hash of the original group/FB post text,
        # so the same post is never cross-posted twice within 24h.
        c.execute("""CREATE TABLE IF NOT EXISTS cross_posts(
            text_hash TEXT PRIMARY KEY, source TEXT, created TEXT,
            request_id INTEGER)""")
        # Migrate DBs created by older versions (missing columns broke
        # profile / invite / search / all-posts with KeyError).
        for table, cols in (
            ("users", {"last_donation": "TEXT", "referred_by": "INTEGER",
                       "referrals": "INTEGER DEFAULT 0",
                       "full_name": "TEXT", "gmail": "TEXT",
                       "whatsapp": "TEXT", "telegram_contact": "TEXT",
                       "address": "TEXT", "availability": "TEXT",
                       "facebook": "TEXT", "upazila": "TEXT", "union_name": "TEXT",
                       "source": "TEXT DEFAULT 'telegram'",
                       "consent": "INTEGER DEFAULT 0",
                       "announced": "INTEGER DEFAULT 0",
                       "photo_file_id": "TEXT", "photo_url": "TEXT"}),
            ("requests", {"emergency": "INTEGER DEFAULT 0",
                          "scope": "TEXT DEFAULT 'district'",
                          "division": "TEXT", "source": "TEXT DEFAULT 'telegram'",
                          "contact_name": "TEXT", "contact_phone": "TEXT",
                          "contact_whatsapp": "TEXT",
                          "contact_telegram": "TEXT",
                          "photo_file_id": "TEXT", "photo_url": "TEXT"}),
        ):
            have = {r[1] for r in c.execute(f"PRAGMA table_info({table})")}
            for col, typ in cols.items():
                if col not in have:
                    c.execute(f"ALTER TABLE {table} ADD COLUMN {col} {typ}")


def ensure_user(user):
    with db() as c:
        row = c.execute("SELECT * FROM users WHERE user_id=?",
                        (user.id,)).fetchone()
        if row is None:
            c.execute(
                "INSERT INTO users(user_id, name, username, created) "
                "VALUES(?,?,?,?)",
                (user.id, user.first_name, user.username,
                 datetime.now(timezone.utc).isoformat()))
        else:
            c.execute("UPDATE users SET name=?, username=? WHERE user_id=?",
                      (user.first_name, user.username, user.id))
    return get_user(user.id)


def get_user(user_id):
    with db() as c:
        return c.execute("SELECT * FROM users WHERE user_id=?",
                         (user_id,)).fetchone()


def stats():
    with db() as c:
        donors = c.execute("SELECT COUNT(*) n FROM users WHERE is_donor=1").fetchone()["n"]
        users = c.execute("SELECT COUNT(*) n FROM users WHERE activated=1").fetchone()["n"]
        districts = c.execute(
            "SELECT COUNT(DISTINCT district) n FROM users WHERE district IS NOT NULL"
        ).fetchone()["n"]
    return donors, users, districts


def eligibility(last_donation):
    """Return (ready_bool, note). 3 months gap between donations."""
    if not last_donation:
        return True, ""
    try:
        last = datetime.fromisoformat(last_donation)
    except ValueError:
        return True, ""
    if last.tzinfo is None:
        last = last.replace(tzinfo=timezone.utc)
    days = (datetime.now(timezone.utc) - last).days
    if days < ELIGIBLE_GAP_DAYS:
        return False, f"⏳ অপেক্ষা করুন — শেষ রক্তদান {days} দিন আগে, আরও {ELIGIBLE_GAP_DAYS-days} দিন বাকি (৩ মাসের ব্যবধান দরকার)"
    return True, f"✅ রক্ত দিতে প্রস্তুত (শেষ দান {days} দিন আগে)"


def _col(d, key):
    try:
        return d[key]
    except (KeyError, IndexError):
        return None


def _wa_link(number):
    digits = "".join(ch for ch in (number or "") if ch.isdigit())
    if digits.startswith("0"):
        digits = "88" + digits
    return f"https://wa.me/{digits}" if len(digits) >= 10 else None


def _validate_photo_url(value):
    """Optional photo link from website/API: https URL only.
    Returns (ok, cleaned_or_None)."""
    value = str(value or "").strip()
    if not value:
        return True, None
    if len(value) > 1000 or " " in value:
        return False, None
    parsed = urllib.parse.urlparse(value)
    if parsed.scheme != "https" or not parsed.hostname:
        return False, None
    return True, value


def donor_line(d, group=None):
    name = _col(d, "full_name") or d["name"]
    loc = d['district'] + (f", {_col(d, 'upazila')} উপজেলা"
                           if _col(d, "upazila") else "") + \
        (f", {_col(d, 'union_name')} ইউনিয়ন"
         if _col(d, "union_name") else "")
    lines = [f"• {name} — {group or d['blood_group']}, {loc}"]
    contact = []
    if d["phone"]:
        contact.append(f"📱 {d['phone']}")
    wa = _col(d, "whatsapp")
    if wa:
        link = _wa_link(wa)
        contact.append(f"💬 WhatsApp: {wa}" + (f" ({link})" if link else ""))
    tg = _col(d, "telegram_contact")
    if tg:
        contact.append(f"✈️ Telegram: {tg}" if tg.startswith("@") or tg[0].isdigit()
                       else f"✈️ Telegram: https://t.me/{tg}")
    elif d["username"]:
        contact.append(f"✈️ https://t.me/{d['username']}")
    if _col(d, "gmail"):
        contact.append(f"✉️ {_col(d, 'gmail')}")
    if _col(d, "facebook"):
        contact.append(f"📘 {_col(d, 'facebook')}")
    if contact:
        lines.append("   " + " / ".join(contact))
    if _col(d, "address"):
        lines.append(f"   📍 ঠিকানা/এলাকা: {_col(d, 'address')}")
    if _col(d, "availability"):
        lines.append(f"   🕐 কবে free: {_col(d, 'availability')}")
    if _col(d, "photo_url"):
        lines.append(f"   🖼️ ছবি: {_col(d, 'photo_url')}")
    _, note = eligibility(_col(d, "last_donation"))
    if note:
        lines.append(f"   {note}")
    return "\n".join(lines)

def donor_post_text(d):
    """Public summary for channel/group: name, group, district and the
    contact routes the donor consented to show (no full address)."""
    name = _col(d, "full_name") or d["name"]
    loc = f"{d['district']} জেলা ({division_of(d['district'])} বিভাগ)"
    if _col(d, "upazila"):
        loc += f", {_col(d, 'upazila')} উপজেলা"
    lines = ["🩸 নতুন রক্তদাতা যোগ দিয়েছেন!",
             f"👤 {name} — {d['blood_group']}",
             f"📍 {loc}"]
    contact = []
    if d["phone"]:
        contact.append(f"📱 {d['phone']}")
    wa = _col(d, "whatsapp")
    if wa:
        link = _wa_link(wa)
        contact.append(f"💬 WhatsApp: {wa}" + (f" ({link})" if link else ""))
    tg = _col(d, "telegram_contact")
    if tg:
        contact.append(f"✈️ Telegram: {tg}" if tg.startswith("@")
                       or tg[:1].isdigit() else f"✈️ Telegram: https://t.me/{tg}")
    elif d["username"]:
        contact.append(f"✈️ https://t.me/{d['username']}")
    if _col(d, "gmail"):
        contact.append(f"✉️ {_col(d, 'gmail')}")
    if _col(d, "facebook"):
        contact.append(f"📘 {_col(d, 'facebook')}")
    if contact:
        lines.append("যোগাযোগ: " + " / ".join(contact))
    if _col(d, "availability"):
        lines.append(f"🕐 কবে free: {_col(d, 'availability')}")
    _, note = eligibility(_col(d, "last_donation"))
    if note:
        lines.append(note)
    lines.append(f"{CROSS_POST_MARKER} — Donor খুঁজতে / register করতে: "
                 f"{BOT_URL}")
    lines.append("⚠️ রক্তের জন্য টাকা নয় — হাসপাতালে যাচাই করে নিন।")
    return "\n".join(lines)


_SOURCE_LABELS = {"website": "website", "telegram_group": "Telegram Group",
                  "facebook_page": "Facebook Page", "telegram": "Telegram"}


def request_post_text(district, group, details, emergency, contact,
                      source="telegram"):
    place = (f"📍 {district} জেলা ({division_of(district)} বিভাগ)\n"
             if district else "")
    return (f"{'🚨 জরুরি! ' if emergency else ''}রক্ত দরকার! "
            f"({_SOURCE_LABELS.get(source, 'Telegram')} থেকে)\n"
            f"{place}"
            f"🩸 Blood group: {group}\n"
            f"বিবরণ: {details}\n"
            f"যোগাযোগ: {contact}\n"
            f"⏰ {REQUEST_EXPIRY_HOURS} ঘণ্টার মধ্যে যোগাযোগ করুন।\n"
            f"{CROSS_POST_MARKER} — Donor register / খুঁজতে: {BOT_URL}\n"
            "⚠️ টাকা লেনদেন করবেন না, হাসপাতালে যাচাই করে রক্ত দিন।")


def _fb_webhook_sync(kind, text, photo_url=None):
    """POST the auto-post text to the optional Facebook webhook."""
    url = FB_POST_WEBHOOK_URL
    if not url:
        return False
    host = urllib.parse.urlparse(url).hostname or ""
    if not (url.startswith("https://")
            or host in ("localhost", "127.0.0.1")):
        print("FB_POST_WEBHOOK_URL must be https; skipped", flush=True)
        return False
    payload = {"kind": kind, "text": text, "source": "blood-donor-bd"}
    if photo_url:
        payload["photo_url"] = photo_url
    body = json.dumps(payload, ensure_ascii=False).encode()
    req = urllib.request.Request(
        url, data=body, method="POST",
        headers={"Content-Type": "application/json; charset=utf-8"})
    with urllib.request.urlopen(req, timeout=10) as resp:
        return 200 <= resp.status < 300


def _fb_page_sync(text, photo_url=None):
    """Post directly to the Facebook Page via Graph API.
    Token comes only from Render env FB_PAGE_ACCESS_TOKEN (never chat).
    With an https photo_url, post the photo with the text as caption."""
    if photo_url:
        url = f"https://graph.facebook.com/v21.0/{FB_PAGE_ID}/photos"
        body = urllib.parse.urlencode(
            {"url": photo_url, "caption": text,
             "access_token": FB_PAGE_ACCESS_TOKEN}).encode()
    else:
        url = f"https://graph.facebook.com/v21.0/{FB_PAGE_ID}/feed"
        body = urllib.parse.urlencode(
            {"message": text, "access_token": FB_PAGE_ACCESS_TOKEN}).encode()
    req = urllib.request.Request(url, data=body, method="POST")
    with urllib.request.urlopen(req, timeout=15) as resp:
        return 200 <= resp.status < 300



# English names for poster fallback when no Bengali font is available
# (e.g. Render's slim image has no Noto Bengali).
DISTRICT_EN = {
    "ঢাকা": "Dhaka", "ফরিদপুর": "Faridpur", "গাজীপুর": "Gazipur",
    "গোপালগঞ্জ": "Gopalganj", "কিশোরগঞ্জ": "Kishoreganj",
    "মাদারীপুর": "Madaripur", "মানিকগঞ্জ": "Manikganj",
    "মুন্সীগঞ্জ": "Munshiganj", "নারায়ণগঞ্জ": "Narayanganj",
    "নরসিংদী": "Narsingdi", "রাজবাড়ী": "Rajbari",
    "শরীয়তপুর": "Shariatpur", "টাঙ্গাইল": "Tangail",
    "বান্দরবান": "Bandarban", "ব্রাহ্মণবাড়িয়া": "Brahmanbaria",
    "চাঁদপুর": "Chandpur", "চট্টগ্রাম": "Chattogram",
    "কুমিল্লা": "Cumilla", "কক্সবাজার": "Cox's Bazar", "ফেনী": "Feni",
    "খাগড়াছড়ি": "Khagrachhari", "লক্ষ্মীপুর": "Lakshmipur",
    "নোয়াখালী": "Noakhali", "রাঙ্গামাটি": "Rangamati",
    "বাগেরহাট": "Bagerhat", "চুয়াডাঙ্গা": "Chuadanga",
    "যশোর": "Jashore", "ঝিনাইদহ": "Jhenaidah", "খুলনা": "Khulna",
    "কুষ্টিয়া": "Kushtia", "মাগুরা": "Magura", "মেহেরপুর": "Meherpur",
    "নড়াইল": "Narail", "সাতক্ষীরা": "Satkhira", "বগুড়া": "Bogura",
    "জয়পুরহাট": "Joypurhat", "নওগাঁ": "Naogaon", "নাটোর": "Natore",
    "চাঁপাইনবাবগঞ্জ": "Chapai Nawabganj", "পাবনা": "Pabna",
    "রাজশাহী": "Rajshahi", "সিরাজগঞ্জ": "Sirajganj",
    "বরগুনা": "Barguna", "বরিশাল": "Barishal", "ভোলা": "Bhola",
    "ঝালকাঠি": "Jhalokati", "পটুয়াখালী": "Patuakhali",
    "পিরোজপুর": "Pirojpur", "হবিগঞ্জ": "Habiganj",
    "মৌলভীবাজার": "Moulvibazar", "সুনামগঞ্জ": "Sunamganj",
    "সিলেট": "Sylhet", "দিনাজপুর": "Dinajpur",
    "গাইবান্ধা": "Gaibandha", "কুড়িগ্রাম": "Kurigram",
    "লালমনিরহাট": "Lalmonirhat", "নীলফামারী": "Nilphamari",
    "পঞ্চগড়": "Panchagarh", "রংপুর": "Rangpur",
    "ঠাকুরগাঁও": "Thakurgaon", "জামালপুর": "Jamalpur",
    "ময়মনসিংহ": "Mymensingh", "নেত্রকোণা": "Netrokona",
    "শেরপুর": "Sherpur",
}
DIVISION_EN = {"ঢাকা": "Dhaka", "চট্টগ্রাম": "Chattogram",
               "খুলনা": "Khulna", "রাজশাহী": "Rajshahi",
               "বরিশাল": "Barishal", "সিলেট": "Sylhet",
               "রংপুর": "Rangpur", "ময়মনসিংহ": "Mymensingh"}

_BENGALI_FONT_PATTERNS = [
    os.path.join(os.path.dirname(os.path.abspath(__file__)),
                 "fonts", "*.ttf"),
    "/usr/share/fonts/**/NotoSansBengali-*.ttf",
    "/usr/share/fonts/**/NotoSerifBengali-*.ttf",
    "/usr/share/fonts/**/*Bengali*.ttf",
    "/usr/share/fonts/**/*HindSiliguri*.ttf",
]
_LATIN_FONT_PATTERNS = [
    "/usr/share/fonts/**/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/**/LiberationSans-Bold.ttf",
    "/usr/share/fonts/**/NotoSans-Bold.ttf",
    "/usr/share/fonts/**/DejaVuSans.ttf",
]


def _find_font(patterns):
    for pattern in patterns:
        hits = sorted(glob.glob(pattern, recursive=True))
        # Prefer a Bold/Black weight when several are present.
        for weight in ("Black", "ExtraBold", "Bold", "SemiBold"):
            for hit in hits:
                if weight in os.path.basename(hit):
                    return hit
        if hits:
            return hits[0]
    return None


def make_poster(kind, blood_group, district, emergency=False):
    """Auto-generated poster (JPEG bytes) for auto-posts with no user
    photo: red design, big blood group, district, bot link, no-money
    warning. Bengali text when a Bengali font exists (bundled fonts/
    next to bot.py, or system Noto), English poster otherwise.
    Returns None on any failure (caller falls back to text post)."""
    try:
        from PIL import Image, ImageDraw, ImageFont
    except Exception as e:
        print(f"poster: Pillow unavailable: {e}", flush=True)
        return None
    try:
        W = H = 1080
        img = Image.new("RGB", (W, H), (255, 255, 255))
        d = ImageDraw.Draw(img)
        for x in range(W):  # red gradient
            d.line([(x, 0), (x, H)], fill=(int(150 + 85 * x / W), 8, 28))
        d.ellipse([-320, -340, 330, 310], fill=(255, 255, 255))
        d.ellipse([760, 700, 1300, 1240], fill=(120, 0, 18))
        # Blood drop (white) top-left area
        cx, cy, r = 140, 175, 78
        d.polygon([(cx, cy - 145), (cx - r + 14, cy + 30),
                   (cx + r - 18, cy + 40)], fill=(200, 10, 35))
        d.ellipse([cx - r, cy - r + 20, cx + r, cy + r + 20],
                  fill=(200, 10, 35))
        d.ellipse([cx - 38, cy + 18, cx + 2, cy + 78],
                  fill=(255, 120, 140))

        bengali_font = _find_font(_BENGALI_FONT_PATTERNS)
        latin_font = _find_font(_LATIN_FONT_PATTERNS)

        def font(size, bengali=False):
            path = bengali_font if bengali else latin_font
            if path:
                return ImageFont.truetype(path, size)
            try:
                return ImageFont.load_default(size=size)
            except TypeError:
                return ImageFont.load_default()

        def centered(text, y, size, fill=(255, 255, 255), bengali=False,
                     max_width=960, x_center=None):
            f = font(size, bengali)
            while size > 24 and d.textlength(text, font=f) > max_width:
                size -= 6
                f = font(size, bengali)
            w = d.textlength(text, font=f)
            d.text((((x_center or W / 2) - w / 2), y), text, font=f, fill=fill)
            return y + size

        division = division_of(district)
        if bengali_font:
            title = ("জরুরি রক্ত দরকার!" if emergency else
                     "রক্ত দরকার!" if kind == "blood_request"
                     else "নতুন রক্তদাতা!")
            place = f"{district} জেলা" + \
                (f" ({division} বিভাগ)" if division else "")
            sub = ("রক্ত দিতে এগিয়ে আসুন" if kind == "blood_request"
                   else "রক্তদাতা যোগ দিয়েছেন")
            warning = "রক্তের জন্য কখনো টাকা নয় — সম্পূর্ণ বিনামূল্যে"
        else:
            title = ("URGENT: BLOOD NEEDED!" if emergency else
                     "BLOOD NEEDED!" if kind == "blood_request"
                     else "NEW BLOOD DONOR!")
            place = DISTRICT_EN.get(district, "Bangladesh") + " District" + \
                (f" ({DIVISION_EN.get(division, '')} Division)"
                 if division else "")
            sub = ("Please come forward to donate"
                   if kind == "blood_request" else "A donor has joined")
            warning = "Never pay for blood - donation is free"

        centered("Blood Donor BD", 80, 64, x_center=660, max_width=760)
        y = centered(title, 335, 88, bengali=bool(bengali_font))
        # Big blood group in a white pill
        d.rounded_rectangle([290, y + 45, 790, y + 285], 70,
                            fill=(255, 255, 255))
        centered(str(blood_group or ""), y + 75, 170, fill=(190, 5, 30))
        y = y + 330
        y = centered(place, y, 62, bengali=bool(bengali_font))
        y = centered(sub, y + 18, 46, fill=(255, 220, 225),
                     bengali=bool(bengali_font))
        # Bot link pill
        d.rounded_rectangle([190, 905, 890, 985], 40, fill=(255, 255, 255))
        centered("t.me/blooddonorbd_bot", 922, 44, fill=(170, 0, 22))
        centered(warning, 1005, 40, bengali=bool(bengali_font))
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=90)
        return buf.getvalue()
    except Exception as e:
        print(f"poster generation failed: {e}", flush=True)
        return None


async def auto_post(bot, kind, text, photo=None, poster=None,
                    tg_chats=None, post_fb=True):
    """Post to Telegram channel + group, and FB webhook if configured.
    photo = Telegram file_id or https photo_url; when present the post
    goes as send_photo with the text as caption (Telegram caption cap
    1024 chars). With no photo but poster={kind,blood_group,district,
    emergency}, an auto-generated poster image is posted instead
    (Telegram only; FB still gets the text). Caption cap
    1024 chars; longer text is truncated in the caption and also sent
    in full right after, so no contact detail is lost). Photo failure
    falls back to a plain text post. Returns number of Telegram
    destinations reached. Never raises — auto-post failure must not
    break registration/request flow.
    tg_chats: Telegram destinations (default channel+group; cross-post
    from the group passes channel only, from Facebook channel+group).
    post_fb=False skips Facebook (post already came from Facebook).
    Every auto-post is stamped with CROSS_POST_MARKER + bot link so
    inbound echoes of our own posts can be recognised and ignored."""
    if CROSS_POST_MARKER not in text or BOT_URL not in text:
        text = f"{text}\n{CROSS_POST_MARKER} — {BOT_URL}"
    photo_url = photo if isinstance(photo, str) and \
        photo.startswith("https://") else None
    poster_bytes = None
    if not photo and poster:
        poster_bytes = await asyncio.to_thread(
            make_poster, poster.get("kind", kind),
            poster.get("blood_group"), poster.get("district"),
            bool(poster.get("emergency")))
    sent = 0
    for chat in (tg_chats if tg_chats is not None
                 else (AUTO_POST_CHANNEL, AUTO_POST_GROUP)):
        if not chat:
            continue
        try:
            if photo or poster_bytes:
                caption = text if len(text) <= 1024 else text[:1021] + "..."
                try:
                    await bot.send_photo(
                        chat,
                        photo=photo or io.BytesIO(poster_bytes),
                        caption=caption)
                except Exception as e:
                    print(f"auto_post {kind} photo -> {chat} failed: {e}; "
                          "falling back to text", flush=True)
                    await bot.send_message(chat, text)
                else:
                    if len(text) > 1024:
                        await bot.send_message(chat, text)
            else:
                await bot.send_message(chat, text)
            sent += 1
        except Exception as e:  # bot not admin / chat missing etc.
            print(f"auto_post {kind} -> {chat} failed: {e}", flush=True)
    if post_fb and FB_POST_WEBHOOK_URL:
        try:
            await asyncio.to_thread(_fb_webhook_sync, kind, text, photo_url)
        except Exception as e:
            print(f"auto_post {kind} -> FB webhook failed: {e}", flush=True)
    if post_fb and FB_PAGE_ACCESS_TOKEN and FB_PAGE_ID:
        try:
            ok = await asyncio.to_thread(_fb_page_sync, text, photo_url)
            print(f"auto_post {kind} -> FB Page {'ok' if ok else 'failed'}", flush=True)
        except Exception as e:
            print(f"auto_post {kind} -> FB Page failed: {e}", flush=True)
    return sent


# ---------------------------------------------------------------------
# Cross-post automation: a blood request posted in ONE place (Telegram
# group member message, or a Facebook Page post via webhook) is parsed,
# stored as a request record, and auto-posted to the other places.
# Loop prevention: our own auto-posts carry CROSS_POST_MARKER + BOT_URL
# and are ignored inbound; bot-authored Telegram messages are ignored.
# Dedupe: same normalised text hash within 24h is cross-posted once.
# ---------------------------------------------------------------------

# A+ / AB- / "O positive" / "বি পজিটিভ"-style is NOT matched (Latin
# letters only, as people normally type the group); emoji forms
# 🅰️➕ / 🅾️➖ are normalised to A+ / O- before matching.
_BLOOD_RE = re.compile(
    r"(?<![A-Za-z])(AB|A|B|O)\s*(?:"
    r"([+-])|(positive|negative|পজিটিভ|নেগেটিভ)\b)", re.IGNORECASE)
# Bangladeshi mobile: 01[3-9]xxxxxxxx, optional +880/880, spaces/dashes.
_PHONE_RE = re.compile(r"(?:\+?880|0)?[\s-]?1[3-9](?:[\s-]?\d){8}\b")
_EMOJI_BLOOD = {"🅰": "A", "🅱": "B", "🅾": "O", "🆎": "AB",
                "➕": "+", "➖": "-", "️": ""}


def _normalise_blood_emoji(text):
    for emoji, plain in _EMOJI_BLOOD.items():
        text = text.replace(emoji, plain)
    return text


def is_own_post(text):
    """True for echoes of our own auto-posts (marker + bot link)."""
    text = text or ""
    return CROSS_POST_MARKER in text and "t.me/blooddonorbd_bot" in text


def _text_hash(text):
    normalised = re.sub(r"\s+", " ", (text or "").strip().lower())
    return hashlib.sha256(normalised.encode("utf-8")).hexdigest()


def parse_blood_post(text):
    """Parse a free-text blood request. Returns dict or None.

    Qualifies only with a blood-group pattern AND (a phone number OR
    the রক্ত/blood keyword) — casual chat mentioning a group alone is
    not turned into a request. District is matched against the 64
    district names (Bangla + English); unknown district stays None
    (request still stored/posted, scope = whole country)."""
    raw = (text or "").strip()
    if not raw or is_own_post(raw):
        return None
    probe = _normalise_blood_emoji(raw)
    m = _BLOOD_RE.search(probe)
    if not m:
        return None
    sign = m.group(2) or ("+" if m.group(3).lower() in
                           ("positive", "পজিটিভ") else "-")
    blood_group = m.group(1).upper() + sign
    if blood_group not in BLOOD_GROUPS:
        return None
    phone = None
    pm = _PHONE_RE.search(probe)
    if pm:
        digits = "".join(ch for ch in pm.group(0) if ch.isdigit())
        if digits.startswith("880"):
            digits = "0" + digits[3:]
        if len(digits) == 11 and digits.startswith("01"):
            phone = digits
    if not phone and "রক্ত" not in raw and "blood" not in raw.lower():
        return None
    district = next((d for d in DISTRICTS if d in raw), None)
    if district is None:
        low = raw.lower()
        district = next((bn for bn, en in DISTRICT_EN.items()
                         if en.lower() in low), None)
    emergency = bool(re.search(r"জরুরি|urgent|emergency", raw,
                               re.IGNORECASE))
    return {"blood_group": blood_group, "phone": phone,
            "district": district, "emergency": emergency,
            "details": raw[:1000]}


def create_cross_request(text, source, contact_name=None,
                         photo_file_id=None, photo_url=None):
    """Store a parsed cross-post as a request record (deduped 24h).
    Returns the request dict, or None when the text does not qualify,
    is our own post, or was already cross-posted within 24 hours."""
    parsed = parse_blood_post(text)
    if parsed is None:
        return None
    text_hash = _text_hash(text)
    now = datetime.now(timezone.utc)
    district = parsed["district"]
    division = division_of(district) if district else None
    scope = "division" if district else "all"
    with db() as c:
        seen = c.execute(
            "SELECT created FROM cross_posts WHERE text_hash=?",
            (text_hash,)).fetchone()
        if seen:
            try:
                seen_at = datetime.fromisoformat(seen["created"])
            except ValueError:
                seen_at = None
            if seen_at and now - seen_at < timedelta(hours=24):
                return None  # duplicate within 24h
        cur = c.execute(
            "INSERT INTO requests(user_id,district,blood_group,details,"
            "created,emergency,scope,division,source,contact_name,"
            "contact_phone,photo_file_id,photo_url) "
            "VALUES(NULL,?,?,?,?,?,?,?,?,?,?,?,?)",
            (district, parsed["blood_group"], parsed["details"],
             now.isoformat(), int(parsed["emergency"]), scope, division,
             source, (contact_name or None), parsed["phone"],
             photo_file_id, photo_url))
        rid = cur.lastrowid
        c.execute(
            "INSERT OR REPLACE INTO cross_posts"
            "(text_hash,source,created,request_id) VALUES(?,?,?,?)",
            (text_hash, source, now.isoformat(), rid))
    return {"id": rid, "source": source, "scope": scope,
            "division": division, "contact_name": contact_name,
            "photo_file_id": photo_file_id, "photo_url": photo_url,
            **parsed}


async def _cross_post_request(bot, req, tg_chats, post_fb):
    """Auto-post a cross-posted request + notify activated donors in
    scope (division, or whole country when district is unknown)."""
    contact = req.get("contact_name") or ""
    if req.get("phone"):
        contact = (contact + f" 📱 {req['phone']}").strip()
    if not contact:
        contact = _SOURCE_LABELS.get(req["source"], req["source"])
    await auto_post(
        bot, "blood_request",
        request_post_text(req["district"], req["blood_group"],
                          req["details"], req["emergency"], contact,
                          source=req["source"]),
        photo=req.get("photo_file_id") or req.get("photo_url"),
        poster=({"kind": "blood_request",
                 "blood_group": req["blood_group"],
                 "district": req["district"],
                 "emergency": req["emergency"]}
                if req["district"] else None),
        tg_chats=tg_chats, post_fb=post_fb)
    with db() as c:
        if req["district"]:
            marks = ",".join("?" * len(DIVISIONS[req["division"]]))
            targets = c.execute(
                f"SELECT user_id,district FROM users WHERE district IN "
                f"({marks}) AND activated=1 AND user_id>0",
                DIVISIONS[req["division"]]).fetchall()
        else:
            targets = c.execute(
                "SELECT user_id,district FROM users WHERE activated=1 "
                "AND user_id>0").fetchall()
    for t in targets:
        try:
            await bot.send_message(
                t["user_id"],
                f"{'🚨 জরুরি! ' if req['emergency'] else ''}রক্ত দরকার! "
                f"({_SOURCE_LABELS.get(req['source'], req['source'])} থেকে)\n"
                + (f"{recipient_label(t['district'], req['district'])}\n"
                   if req["district"] else "")
                + f"Blood group: {req['blood_group']}\n"
                f"বিবরণ: {req['details']}\nযোগাযোগ: {contact}\n"
                "⚠️ টাকা লেনদেন করো না, হাসপাতালে যাচাই করে রক্ত দাও।")
        except Exception:
            pass


def _is_cross_post_group(chat):
    """Message chat is the configured TG_GROUP_ID (id or @username)."""
    if chat is None or getattr(chat, "type", None) not in (
            "group", "supergroup"):
        return False
    wanted = TG_GROUP_ID.strip()
    if not wanted:
        return False
    if str(getattr(chat, "id", "")) == wanted:
        return True
    username = getattr(chat, "username", None)
    return bool(username) and wanted.lstrip("@").lower() == username.lower()


async def handle_group_text(bot, text, contact_name=None,
                            photo_file_id=None):
    """Telegram-group cross-post core (testable): parse+store, then
    auto-post to channel + Facebook Page (not back into the group).
    Returns the request dict or None (not a blood post / duplicate /
    own post)."""
    req = create_cross_request(text, "telegram_group",
                               contact_name=contact_name,
                               photo_file_id=photo_file_id)
    if req is None:
        return None
    await _cross_post_request(bot, req, tg_chats=(AUTO_POST_CHANNEL,),
                              post_fb=True)
    return req


async def on_group_message(update: Update,
                           context: ContextTypes.DEFAULT_TYPE):
    """Member message in the Telegram group -> cross-post everywhere.
    Requires bot admin + privacy mode off, else Telegram only delivers
    commands/mentions/replies to the bot. Own/bot posts are ignored."""
    msg = update.effective_message
    if msg is None or not _is_cross_post_group(update.effective_chat):
        return
    sender = update.effective_user
    if sender is not None and getattr(sender, "is_bot", False):
        return  # never react to bots (incl. ourselves) — loop guard
    text = msg.text or msg.caption or ""
    photos = getattr(msg, "photo", None) or []
    req = await handle_group_text(
        context.bot, text,
        contact_name=(sender.full_name if sender else None),
        photo_file_id=photos[-1].file_id if photos else None)
    if req is not None:
        try:
            await msg.reply_text(
                "✅ আপনার রক্তের request-টি Channel ও Facebook Page-এও "
                "post করা হয়েছে, donor-দের জানানো হয়েছে।\n"
                f"{CROSS_POST_MARKER} — Donor খুঁজতে/register করতে: "
                f"{BOT_URL}\n"
                "⚠️ রক্তের জন্য কখনো টাকা নয়।")
        except Exception as e:
            print(f"group cross-post reply failed: {e}", flush=True)


def fb_signature_ok(body, header):
    """X-Hub-Signature-256 check. No FB_APP_SECRET set = check skipped
    (webhook still gated by the verify token at subscription time)."""
    if not FB_APP_SECRET:
        return True
    if not header or not header.startswith("sha256="):
        return False
    expected = hmac.new(FB_APP_SECRET.encode(), body or b"",
                        hashlib.sha256).hexdigest()
    return secrets.compare_digest(header[len("sha256="):], expected)


async def process_fb_payload(bot, payload):
    """Facebook Page webhook events -> cross-post to Telegram channel
    + group (never back to Facebook). Returns requests created.
    Only new feed posts (verb=add) with a blood pattern qualify;
    posts carrying our marker are our own echoes and are skipped."""
    created = 0
    for entry in (payload or {}).get("entry", []) or []:
        for change in entry.get("changes", []) or []:
            if change.get("field") != "feed":
                continue
            value = change.get("value", {}) or {}
            if value.get("verb") not in (None, "add"):
                continue
            if value.get("item") not in (None, "post", "status", "photo",
                                         "video", "share"):
                continue
            text = value.get("message") or value.get("story") or ""
            if not text or is_own_post(text):
                continue
            sender = value.get("from", {}) or {}
            req = create_cross_request(
                text, "facebook_page",
                contact_name=sender.get("name"))
            if req is None:
                continue
            await _cross_post_request(
                bot, req,
                tg_chats=(AUTO_POST_CHANNEL, AUTO_POST_GROUP),
                post_fb=False)
            created += 1
    return created


async def announce_donor(bot, user_id):
    """Post a newly-registered donor once (announced flag = no dupes
    on profile updates / website re-registration)."""
    row = get_user(user_id)
    if not row or not row["is_donor"] or _col(row, "announced"):
        return 0
    sent = await auto_post(bot, "new_donor", donor_post_text(row),
                           photo=_col(row, "photo_file_id")
                           or _col(row, "photo_url"),
                           poster={"kind": "new_donor",
                                   "blood_group": row["blood_group"],
                                   "district": row["district"]})
    if sent:  # only mark when it actually reached Telegram
        with db() as c:
            c.execute("UPDATE users SET announced=1 WHERE user_id=?",
                      (user_id,))
    return sent


def join_links():
    raw = DEFAULT_JOIN_LINKS  # gate: Blood Donor group/channel only
    links = []
    for part in raw.split(","):
        if "|" in part:
            name, url = part.split("|", 1)
            if name.strip() and url.strip():
                links.append((name.strip(), url.strip()))
    return links


def gate_markup():
    rows = [[InlineKeyboardButton(f"➡️ {name}-এ Join করো", url=url)]
            for name, url in join_links()]
    rows.append([InlineKeyboardButton("✅ Join করেছি",
                                      callback_data="activate")])
    return InlineKeyboardMarkup(rows)


def menu():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🩸 Donor হিসেবে Register", callback_data="donor"),
         InlineKeyboardButton("🔎 Donor খুঁজো", callback_data="search")],
        [InlineKeyboardButton("🚨 রক্ত দরকার (Request)", callback_data="request"),
         InlineKeyboardButton("👤 আমার Profile", callback_data="profile")],
        [InlineKeyboardButton("🌍 সব জেলার পোস্ট", callback_data="all_posts"),
         InlineKeyboardButton("🩸 কে কে রক্ত দিতে চায়", callback_data="donors")],
        [InlineKeyboardButton("📍 জেলা বদলাও", callback_data="change_district"),
         InlineKeyboardButton("👥 বন্ধুদের Invite", callback_data="invite")],
        [InlineKeyboardButton("🗺️ বিভাগ অনুযায়ী", callback_data="division"),
         InlineKeyboardButton("📰 রক্তদান News", callback_data="news")],
        [InlineKeyboardButton("ℹ️ সাহায্য / নিয়ম", callback_data="help")],
        [InlineKeyboardButton("👥 Telegram Group", url=GROUP_URL),
         InlineKeyboardButton("📢 Telegram Channel", url=CHANNEL_URL)],
    ] + ([[InlineKeyboardButton("🌐 Website", url=WEBSITE_URL)]]
         if WEBSITE_URL else [])
      + ([[InlineKeyboardButton("📘 Facebook Page", url=FACEBOOK_PAGE_URL)]]
         if FACEBOOK_PAGE_URL else []))


REPLY_LABELS = {
    "🩸 Donor Register": "donor", "🔎 Donor খুঁজো": "search",
    "🚨 রক্ত দরকার": "request", "👤 আমার Profile": "profile",
    "🌍 সব জেলার পোস্ট": "all_posts", "🩸 কে কে রক্ত দিতে চায়": "donors",
    "📍 জেলা বদলাও": "change_district", "👥 Invite": "invite",
    "ℹ️ সাহায্য": "help", "🗺️ বিভাগ অনুযায়ী": "division",
    "📰 রক্তদান News": "news",
    "🏠 Menu": "menu",
}


def main_keyboard():
    labels = list(REPLY_LABELS)
    rows = [[KeyboardButton(labels[i])] +
            ([KeyboardButton(labels[i + 1])] if i + 1 < len(labels) else [])
            for i in range(0, len(labels), 2)]
    return ReplyKeyboardMarkup(rows, resize_keyboard=True,
                               is_persistent=True)


async def present(message, text, reply_markup=None, edit=False):
    """Show a screen: edit the tapped message in place (professional
    bots never stack a new message per tap), fall back to a fresh
    reply if editing is impossible (old/photo message, etc.)."""
    if edit:
        if isinstance(reply_markup, ReplyKeyboardMarkup):
            reply_markup = menu()  # edits accept inline keyboards only
        try:
            await message.edit_message_text(text, reply_markup=reply_markup)
            return
        except Exception as exc:
            if "not modified" in str(exc).lower():
                return
    await message.reply_text(text, reply_markup=reply_markup)


class _EditMessage:
    """Wraps a callback message so every reply_text() from on_button
    and its helpers edits that same message instead of stacking."""
    def __init__(self, message):
        self._raw = message
    @property
    def chat_id(self):
        return getattr(self._raw, "chat_id", None)
    async def reply_text(self, text, reply_markup=None, **kw):
        await present(self._raw, text, reply_markup=reply_markup, edit=True)


async def reply_long(message, text, reply_markup=None):
    """Telegram rejects messages over 4096 chars; send in chunks.
    First chunk edits the tapped message; extra chunks are new."""
    chunks, cur = [], ""
    for line in text.split("\n"):
        line = line[:3500]
        if len(cur) + len(line) + 1 > 3500 and cur:
            chunks.append(cur); cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        chunks.append(cur)
    raw = getattr(message, "_raw", message)
    for i, chunk in enumerate(chunks):
        target = message if i == 0 else raw
        await target.reply_text(
            chunk, reply_markup=reply_markup if i == len(chunks) - 1 else None)


def district_markup(mode, page=0):
    pages = (len(DISTRICTS) + PAGE_SIZE - 1) // PAGE_SIZE
    page = max(0, min(page, pages - 1))
    chunk = DISTRICTS[page * PAGE_SIZE:(page + 1) * PAGE_SIZE]
    rows = []
    for i in range(0, len(chunk), 3):
        rows.append([
            InlineKeyboardButton(
                name,
                callback_data=f"dpick:{mode}:{page * PAGE_SIZE + i + j}")
            for j, name in enumerate(chunk[i:i + 3])])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ আগের", callback_data=f"dpage:{mode}:{page - 1}"))
    nav.append(InlineKeyboardButton(f"{page + 1}/{pages}",
                                    callback_data="noop"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "পরের ➡️", callback_data=f"dpage:{mode}:{page + 1}"))
    rows.append(nav)
    return InlineKeyboardMarkup(rows)


def group_markup(prefix):
    rows = []
    for i in range(0, len(BLOOD_GROUPS), 4):
        rows.append([InlineKeyboardButton(g, callback_data=f"{prefix}:{i + j}")
                     for j, g in enumerate(BLOOD_GROUPS[i:i + 4])])
    return InlineKeyboardMarkup(rows)


def division_markup():
    rows = []
    for i in range(0, len(DIVISION_NAMES), 2):
        rows.append([InlineKeyboardButton(
            f"🗺️ {name} বিভাগ", callback_data=f"divpick:{i + j}")
            for j, name in enumerate(DIVISION_NAMES[i:i + 2])])
    return InlineKeyboardMarkup(rows)


def division_select_markup(mode):
    rows = []
    for i in range(0, len(DIVISION_NAMES), 2):
        rows.append([InlineKeyboardButton(
            f"🗺️ {name} বিভাগ", callback_data=f"divsel:{mode}:{i + j}")
            for j, name in enumerate(DIVISION_NAMES[i:i + 2])])
    return InlineKeyboardMarkup(rows)


def district_in_division_markup(mode, division):
    rows, chunk = [], DIVISIONS[division]
    for i in range(0, len(chunk), 3):
        rows.append([InlineKeyboardButton(
            name, callback_data=f"dpick:{mode}:{DISTRICTS.index(name)}")
            for name in chunk[i:i + 3]])
    rows.append([InlineKeyboardButton(
        "⬅️ অন্য বিভাগ", callback_data=f"divlist:{mode}")])
    return InlineKeyboardMarkup(rows)


async def ask_upazila(message, context, next_step="home", prefix=""):
    context.user_data["awaiting"] = "upazila"
    context.user_data["upazila_next"] = next_step
    await message.reply_text(
        prefix +
        "🏘️ তোমার উপজেলার নাম লিখে পাঠাও (যেমন: সদর, পলাশবাড়ী)।\n"
        "এটা optional — না দিতে চাইলে Skip করো।",
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("⏭️ Skip", callback_data="upazila_skip")]]))


async def ask_union(message, context, next_step="home"):
    context.user_data["awaiting"] = "union_name"
    context.user_data["union_next"] = next_step
    await message.reply_text(
        "🏡 তোমার ইউনিয়নের নাম লিখে পাঠাও।\n"
        "এটা optional — ইউনিয়ন না থাকলে / না জানলে Skip করো, "
        "বিভাগ/জেলা/উপজেলাই যথেষ্ট।",
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("⏭️ Skip", callback_data="union_skip")]]))


async def _after_location(message, context, user_id, next_step):
    if next_step == "reg_done":
        context.user_data["location_asked"] = True
        await ask_reg_field(message, context, len(REG_FIELDS))
    else:
        await show_home(message, user_id)


def _division_from_idx(raw):
    if not raw.isdigit() or int(raw) >= len(DIVISION_NAMES):
        return None
    return DIVISION_NAMES[int(raw)]


async def ask_request_scope(message, context):
    district = context.user_data.get("request_district")
    division = division_of(district)
    await message.reply_text(
        f"📍 রক্ত দরকার: {district} জেলা ({division} বিভাগ)\n"
        "এই খবর কাদের কাছে পাঠাবো?\n"
        f"সাধারণত {district} জেলা + পুরো {division} বিভাগের সবাই "
        "খবর পায়।",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton(
                f"📍🗺️ {district} জেলা + পুরো {division} বিভাগ",
                callback_data="scope:division")],
            [InlineKeyboardButton("🌍 সারা বাংলাদেশ",
                                  callback_data="scope:all")],
        ]))


async def show_home(message, user_id, prefix=""):
    row = get_user(user_id)
    if not row or not row["activated"]:
        await message.reply_text(
            prefix + "স্বাগতম! অ্যাকাউন্ট active করতে আগে এগুলোতে join করো, "
            "তারপর ✅ Join করেছি চাপ দাও।", reply_markup=gate_markup())
    elif not row["district"]:
        await message.reply_text(
            prefix + "তুমি কোন বিভাগে থাকো? আগে বিভাগ, তারপর জেলা select করো — "
            "তোমার জেলা ও পুরো বিভাগের রক্তের খবর পাবে। কেউ সারা "
            "বাংলাদেশে request পাঠালে সেই খবরও পাবে।",
            reply_markup=division_select_markup("own"))
    else:
        donors, users, districts = stats()
        await message.reply_text(
            prefix + f"🩸 Blood Donor BD — সারা বাংলাদেশ\n"
            f"তোমার জেলা: {row['district']} "
            f"({division_of(row['district'])} বিভাগ)"
            + (f", {_col(row, 'upazila')} উপজেলা"
               if _col(row, "upazila") else "")
            + (f", {_col(row, 'union_name')} ইউনিয়ন"
               if _col(row, "union_name") else "") + "\n"
            "নিজের জেলা ও পুরো বিভাগের request পাবে; কেউ সারা "
            "বাংলাদেশে পাঠালে তাও পাবে।\n\n"
            f"📊 মোট donor: {donors} জন | User: {users} জন | "
            f"{districts} জেলায় ছড়িয়ে আছে",
            reply_markup=main_keyboard())


async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    existed = get_user(update.effective_user.id) is not None
    ensure_user(update.effective_user)
    if not existed and context.args and context.args[0].startswith("ref_"):
        try:
            ref = int(context.args[0][4:])
        except ValueError:
            ref = None
        if ref and ref != update.effective_user.id and get_user(ref):
            with db() as c:
                c.execute("UPDATE users SET referred_by=? WHERE user_id=?",
                          (ref, update.effective_user.id))
                c.execute("UPDATE users SET referrals=COALESCE(referrals,0)+1 "
                          "WHERE user_id=?", (ref,))
    await show_home(update.message, update.effective_user.id)


async def ask_last_donation(message, context):
    context.user_data["awaiting"] = "last_donation"
    await message.reply_text(
        "শেষ কবে রক্ত দিয়েছিলে? তারিখ লিখে পাঠাও (উদাহরণ: 2026-10-05)।\n"
        "নিয়ম: দুইবার রক্তদানের মাঝে অন্তত ৩ মাস ব্যবধান থাকতে হয়।\n"
        "কখনো দাওনি / মনে নেই হলে Skip করো।",
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("⏭️ Skip / কখনো দিইনি",
                                 callback_data="donation_skip")]]))


REG_FIELDS = [
    ("full_name", "👤 তোমার পুরো নাম লিখে পাঠাও (যেমন: মোঃ রহিম উদ্দিন)।"),
    ("gmail", "✉️ তোমার Gmail address লিখে পাঠাও।"),
    ("whatsapp", "💬 WhatsApp number লিখে পাঠাও (phone number-ই WhatsApp হলে সেটাই দাও)।"),
    ("telegram_contact", "✈️ Telegram number অথবা username লিখে পাঠাও (যেমন: @username)।"),
    ("address", "📍 তোমার সম্পূর্ণ ঠিকানা লিখে পাঠাও (বাধ্যতামূলক) — "
                "বাসা/গ্রাম, রাস্তা/এলাকা, উপজেলা, জেলা (যেমন: গ্রাম: চরপাড়া, "
                "স্টেশন রোড, গাইবান্ধা সদর, গাইবান্ধা)। ইউনিয়ন না থাকলে / "
                "না জানলে বিভাগ/জেলা/উপজেলা লিখলেই যথেষ্ট।"),
    ("availability", "🕐 তুমি কবে / কখন free থাকো রক্ত দিতে? লিখে পাঠাও (যেমন: শুক্রবার সারাদিন, প্রতিদিন সন্ধ্যার পর)।"),
    ("facebook", "📘 তোমার Facebook profile link লিখে পাঠাও।"),
]
REG_KEYS = [k for k, _ in REG_FIELDS]


def _validate_field(key, text):
    """Light validation; return (ok, stored_value, error_msg)."""
    text = text.strip()[:300]
    if key == "gmail":
        if "@" not in text or "." not in text.split("@")[-1] or " " in text:
            return False, None, "সঠিক Gmail address দাও (যেমন: name@gmail.com), অথবা Skip করো।"
        return True, text.lower(), ""
    if key == "whatsapp":
        digits = "".join(ch for ch in text if ch.isdigit() or ch == "+")
        if len("".join(ch for ch in digits if ch.isdigit())) < 10:
            return False, None, "সঠিক WhatsApp number দাও, অথবা Skip করো।"
        return True, digits, ""
    if key == "telegram_contact":
        value = text.replace("https://t.me/", "").replace("t.me/", "").strip()
        if len(value) < 3:
            return False, None, "Telegram number/username ঠিক করে দাও, অথবা Skip করো।"
        return True, value, ""
    if key == "facebook":
        value = text
        if " " in value or len(value) < 3:
            return False, None, "Facebook profile link দাও, অথবা Skip করো।"
        if "://" in value or value.startswith(("www.", "facebook.", "fb.")):
            host = urllib.parse.urlparse(
                value if "://" in value else "https://" + value).hostname or ""
            if not (host == "facebook.com" or host.endswith(".facebook.com")
                    or host == "fb.com" or host.endswith(".fb.com")):
                return False, None, "Facebook profile link দাও, অথবা Skip করো।"
            if "://" not in value:
                value = "https://" + value
        else:
            value = f"https://www.facebook.com/{value.lstrip('@')}"
        return True, value, ""
    if key == "address" and len(text) < 5:
        return False, None, ("সম্পূর্ণ ঠিকানা লিখে পাঠাও (বাধ্যতামূলক)। "
                             "ইউনিয়ন না থাকলে বিভাগ/জেলা/উপজেলা লিখলেই যথেষ্ট।")
    if len(text) < 2:
        return False, None, "আরেকটু বিস্তারিত লিখে পাঠাও, অথবা Skip করো।"
    return True, text, ""



PHOTO_SKIP_WORDS = {"skip", "⏭️ skip", "no", "না", "নাই", "নেই", "skip করো"}


async def ask_photo(message, context, kind):
    """Optional photo step for donor registration / blood request.
    kind = "donor" | "request". Send a photo, or Skip (button/text)."""
    context.user_data["awaiting"] = f"photo:{kind}"
    what = ("তোমার নিজের একটা ছবি" if kind == "donor"
            else "রোগী/হাসপাতালের কাগজের একটা ছবি")
    await message.reply_text(
        f"🖼️ {what} পাঠাতে চাইলে এখন ছবিটা পাঠাও — post-এর সাথে ছবিটা "
        "যাবে, মানুষ সহজে চিনতে/বিশ্বাস করতে পারবে।\n"
        "এটা সম্পূর্ণ optional — ছবি না দিতে চাইলে Skip করো।",
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("⏭️ Skip (ছবি দেব না)",
                                 callback_data=f"photo_skip:{kind}")]]))


async def _finish_donor_registration(message, context, user_id):
    context.user_data.pop("awaiting", None)
    context.user_data.pop("photo_asked", None)
    if user_id:  # new donor -> channel + group (+ FB) once, with photo
        await announce_donor(context.bot, user_id)
    await message.reply_text(
        "✅ Donor registration সম্পূর্ণ! তোমার জেলায় রক্ত দরকার হলে "
        "খবর পাবে। Profile থেকে সব তথ্য দেখতে পারো।",
        reply_markup=menu())


async def _finish_request(message, context, user, photo_file_id=None):
    """Insert the pending blood request, notify scope users, auto-post
    (with photo when given). Pending fields live in user_data."""
    context.user_data.pop("awaiting", None)
    district = context.user_data.pop("request_district", None)
    group = context.user_data.pop("request_group", None)
    emergency = context.user_data.pop("request_emergency", 0)
    scope = context.user_data.pop("request_scope", "division")
    text = context.user_data.pop("request_details_text", "")
    if scope not in ("district", "division", "all"):
        scope = "division"
    if scope == "district":
        # Default: own district AND whole own division are notified.
        scope = "division"
    if not district or not group:
        await show_home(message, user.id)
        return
    division = division_of(district)
    text = text[:1000]
    with db() as c:
        c.execute(
            "INSERT INTO requests(user_id, district, blood_group, "
            "details, created, emergency, scope, division, photo_file_id) "
            "VALUES(?,?,?,?,?,?,?,?,?)",
            (user.id, district, group, text,
             datetime.now(timezone.utc).isoformat(), emergency,
             scope, division, photo_file_id))
        # Default notify: own district AND whole own division;
        # scope=all widens to all Bangladesh. One query over
        # distinct users, so nobody gets a duplicate.
        if scope == "all":
            targets = c.execute(
                "SELECT user_id, district FROM users "
                "WHERE activated=1 AND user_id!=?",
                (user.id,)).fetchall()
        else:
            marks = ",".join("?" * len(DIVISIONS[division]))
            targets = c.execute(
                f"SELECT user_id, district FROM users "
                f"WHERE district IN ({marks}) "
                "AND activated=1 AND user_id!=?",
                (*DIVISIONS[division], user.id)).fetchall()
    contact = f"@{user.username}" if user.username else user.first_name
    sent = 0
    for t in targets:
        try:
            await context.bot.send_message(
                t["user_id"],
                f"{'🚨 জরুরি! ' if emergency else ''}রক্ত দরকার!\n"
                f"{recipient_label(t['district'], district)}\n"
                f"জেলা: {district} ({division} বিভাগ)\n"
                f"খবর পাঠানো হয়েছে: {scope_label(scope, district)}\n"
                f"Blood group: {group}\nবিবরণ: {text}\n"
                f"যোগাযোগ: {contact}\n"
                f"⏰ {REQUEST_EXPIRY_HOURS} ঘণ্টার মধ্যে যোগাযোগ করো, "
                "এরপর request-এর মেয়াদ শেষ।\n"
                "⚠️ টাকা লেনদেন করো না, হাসপাতালে যাচাই করে রক্ত দাও।")
            sent += 1
        except Exception:
            pass
    await auto_post(context.bot, "blood_request", request_post_text(
        district, group, text, emergency, contact), photo=photo_file_id,
        poster={"kind": "blood_request", "blood_group": group,
                "district": district, "emergency": emergency})
    await message.reply_text(
        f"✅ Request পাঠানো হয়েছে {scope_label(scope, district)}-এর "
        f"{sent} জনকে।\n"
        f"⏰ {REQUEST_EXPIRY_HOURS} ঘণ্টা পর এই request-এর মেয়াদ শেষ হবে।",
        reply_markup=menu())


async def on_photo(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Photo sent during the optional photo step (donor/request)."""
    if update.effective_chat is None or \
            update.effective_chat.type != "private":
        return  # group photos handled by on_group_message (caption)
    user = update.effective_user
    row = ensure_user(user)
    awaiting = context.user_data.get("awaiting") or ""
    if not row["activated"] or not awaiting.startswith("photo:"):
        return  # stray photo outside a flow: ignore, as before
    kind = awaiting.split(":", 1)[1]
    photos = update.message.photo or []
    file_id = photos[-1].file_id if photos else None  # largest size
    if kind == "donor":
        if file_id:
            with db() as c:
                c.execute("UPDATE users SET photo_file_id=? WHERE user_id=?",
                          (file_id, user.id))
        await _finish_donor_registration(update.message, context, user.id)
    elif kind == "request":
        await _finish_request(update.message, context, user,
                              photo_file_id=file_id)


async def ask_reg_field(message, context, index, prefix=""):
    if index >= len(REG_FIELDS):
        context.user_data.pop("awaiting", None)
        # Hierarchy: division > district > upazila (typed, optional).
        _uid = getattr(message, "chat_id", None)
        _row = get_user(_uid) if _uid else None
        _loc_row = None if context.user_data.get("location_asked") else _row
        if _loc_row is not None and not _col(_loc_row, "upazila"):
            await ask_upazila(message, context, next_step="reg_done")
            return
        if _loc_row is not None and not _col(_loc_row, "union_name"):
            await ask_union(message, context, next_step="reg_done")
            return
        if not context.user_data.get("photo_asked"):
            context.user_data["photo_asked"] = True
            await ask_photo(message, context, "donor")
            return
        await _finish_donor_registration(message, context, _uid)
        return
    key, prompt = REG_FIELDS[index]
    context.user_data["awaiting"] = f"reg:{key}"
    intro = ""
    if index == 0:
        intro = ("আরও কিছু তথ্য দিলে রক্ত যার দরকার সে সহজে তোমার সাথে "
                 "যোগাযোগ করতে পারবে — এক ঠিকানায় না পেলে অন্য ঠিকানায়।\n"
                 "⚠️ যেসব তথ্য দেবে সেগুলো রক্ত খোঁজা মানুষেরা donor list-এ "
                 "দেখতে পাবে। প্রতিটাই optional, চাইলে Skip করতে পারো।\n\n")
    markup = None if key == "address" else InlineKeyboardMarkup([[
        InlineKeyboardButton("⏭️ Skip", callback_data=f"reg_skip:{key}")]])
    await message.reply_text(
        prefix + intro + prompt + f"\n({index + 1}/{len(REG_FIELDS)})",
        reply_markup=markup)


async def on_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat is None or \
            update.effective_chat.type != "private":
        return  # group messages go to on_group_message, not user flows
    user = update.effective_user
    row = ensure_user(user)
    if not row["activated"]:
        await show_home(update.message, user.id)
        return
    text = (update.message.text or "").strip()
    if text in REPLY_LABELS:
        context.user_data.pop("awaiting", None)
        await _dispatch(update, context, REPLY_LABELS[text])
        return
    awaiting = context.user_data.get("awaiting")
    if awaiting == "upazila":
        if len(text) < 2 or len(text) > 100:
            await update.message.reply_text(
                "উপজেলার নাম ঠিক করে লিখে পাঠাও, অথবা Skip করো।",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏭️ Skip",
                                         callback_data="upazila_skip")]]))
            return
        context.user_data.pop("awaiting", None)
        nxt = context.user_data.pop("upazila_next", "home")
        with db() as c:
            c.execute("UPDATE users SET upazila=? WHERE user_id=?",
                      (text, user.id))
        row = get_user(user.id)
        await update.message.reply_text(
            f"✅ ঠিকানা: {division_of(row['district'])} বিভাগ > "
            f"{row['district']} জেলা > {text} উপজেলা")
        await ask_union(update.message, context, next_step=nxt)
    elif awaiting == "union_name":
        if len(text) < 2 or len(text) > 100:
            await update.message.reply_text(
                "ইউনিয়নের নাম ঠিক করে লিখে পাঠাও, অথবা Skip করো।",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏭️ Skip",
                                         callback_data="union_skip")]]))
            return
        context.user_data.pop("awaiting", None)
        nxt = context.user_data.pop("union_next", "home")
        with db() as c:
            c.execute("UPDATE users SET union_name=? WHERE user_id=?",
                      (text, user.id))
        await update.message.reply_text(f"✅ ইউনিয়ন: {text}")
        await _after_location(update.message, context, user.id, nxt)
    elif awaiting == "phone":
        digits = "".join(ch for ch in text if ch.isdigit() or ch == "+")
        if len(digits) < 10:
            await update.message.reply_text(
                "সঠিক mobile number দাও, অথবা Skip চাপ দাও।",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏭️ Skip", callback_data="phone_skip")]]))
            return
        with db() as c:
            c.execute("UPDATE users SET phone=? WHERE user_id=?",
                      (digits, user.id))
        await ask_last_donation(update.message, context)
    elif awaiting == "last_donation":
        context.user_data.pop("awaiting", None)
        value = None
        for fmt in ("%Y-%m-%d", "%d-%m-%Y", "%d/%m/%Y"):
            try:
                value = datetime.strptime(text, fmt).replace(
                    tzinfo=timezone.utc).isoformat()
                break
            except ValueError:
                continue
        if value and datetime.fromisoformat(value) > datetime.now(timezone.utc):
            await update.message.reply_text(
                "ভবিষ্যতের তারিখ দেওয়া যাবে না। শেষ রক্তদানের আসল তারিখ "
                "লিখে পাঠাও, অথবা Skip করো।",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏭️ Skip", callback_data="donation_skip")]]))
            context.user_data["awaiting"] = "last_donation"
        elif value:
            with db() as c:
                c.execute("UPDATE users SET last_donation=? WHERE user_id=?",
                          (value, user.id))
            ready, note = eligibility(value)
            if note:
                await update.message.reply_text(note)
            await ask_reg_field(update.message, context, 0)
        else:
            await update.message.reply_text(
                "তারিখটা বুঝতে পারিনি। উদাহরণ: 2026-10-05 — আবার লিখে পাঠাও, "
                "অথবা Skip করো।",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏭️ Skip", callback_data="donation_skip")]]))
            context.user_data["awaiting"] = "last_donation"
    elif awaiting and awaiting.startswith("reg:"):
        key = awaiting[4:]
        if key not in REG_KEYS:
            context.user_data.pop("awaiting", None)
            await show_home(update.message, user.id)
            return
        ok, value, err = _validate_field(key, text)
        if not ok:
            markup = None if key == "address" else InlineKeyboardMarkup([[
                InlineKeyboardButton("⏭️ Skip",
                                     callback_data=f"reg_skip:{key}")]])
            await update.message.reply_text(err, reply_markup=markup)
            return
        with db() as c:
            c.execute(f"UPDATE users SET {key}=? WHERE user_id=?",
                      (value, user.id))
        await ask_reg_field(update.message, context, REG_KEYS.index(key) + 1)
    elif awaiting and awaiting.startswith("photo:"):
        if text.lower() in PHOTO_SKIP_WORDS:
            kind = awaiting.split(":", 1)[1]
            if kind == "donor":
                await _finish_donor_registration(update.message, context,
                                                 user.id)
            elif kind == "request":
                await _finish_request(update.message, context, user)
            else:
                context.user_data.pop("awaiting", None)
                await show_home(update.message, user.id)
        else:
            kind = awaiting.split(":", 1)[1]
            await update.message.reply_text(
                "🖼️ ছবি পাঠাতে চাইলে ছবিটা পাঠাও, না হলে Skip করো।",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton(
                        "⏭️ Skip (ছবি দেব না)",
                        callback_data=f"photo_skip:{kind}")]]))
    elif awaiting == "request_details":
        # Stash the request, then optional photo step; _finish_request
        # (photo / skip) inserts, notifies and auto-posts.
        context.user_data["request_details_text"] = text[:1000]
        if not context.user_data.get("request_district") or \
                not context.user_data.get("request_group"):
            context.user_data.pop("awaiting", None)
            await show_home(update.message, user.id)
            return
        await ask_photo(update.message, context, "request")
    else:
        await show_home(update.message, user.id)


async def on_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if q.message is None:
        return
    # Real button tap -> edit that message in place for every screen.
    # _FakeQuery (reply-keyboard/command) sits on the user's own
    # message, which cannot be edited, so it replies normally.
    msg = q.message if isinstance(q, _FakeQuery) else _EditMessage(q.message)
    user = q.from_user
    row = ensure_user(user)
    data = q.data

    if data == "noop":
        return
    if data == "activate":
        with db() as c:
            c.execute("UPDATE users SET activated=1 WHERE user_id=?",
                      (user.id,))
        await show_home(msg, user.id,
                        prefix="🎉 তোমার অ্যাকাউন্ট active হয়ে গেছে!\n\n")
        return
    if not row["activated"]:
        await show_home(msg, user.id)
        return

    if data == "menu":
        await show_home(msg, user.id)
    elif data == "news":
        await show_news_menu(msg, row)
    elif data.startswith("news:"):
        kind = data.split(":", 1)[1]
        if kind == "all":
            await show_news(msg, "all", None, row)
        elif kind == "my_district":
            if row["district"]:
                await show_news(msg, "district", row["district"], row)
            else:
                await msg.reply_text(
                    "আগে তোমার জেলা select করো, অথবা জেলা বেছে নাও:",
                    reply_markup=news_scope_markup(row))
        elif kind == "my_division":
            if row["district"]:
                await show_news(msg, "division",
                                division_of(row["district"]), row)
            else:
                await msg.reply_text(
                    "আগে তোমার জেলা select করো, অথবা বিভাগ বেছে নাও:",
                    reply_markup=news_scope_markup(row))
        elif kind == "choose":
            await msg.reply_text(
                "📰 কোন বিভাগের News দেখবে? বিভাগ select করো, "
                "তারপর জেলা বেছে নিতে পারবে:",
                reply_markup=division_select_markup("news"))
        elif kind.startswith("division:"):
            division = _division_from_idx(kind.split(":", 1)[1])
            if division:
                await show_news(msg, "division", division, row)
            else:
                await show_news_menu(msg, row)
        else:
            await show_news_menu(msg, row)

    elif data.startswith("dpage:"):
        parts = data.split(":")
        if len(parts) != 3 or not parts[2].lstrip("-").isdigit():
            await show_home(msg, user.id); return
        _, mode, page = parts
        await msg.reply_text("জেলা select করো:",
                                   reply_markup=district_markup(mode, int(page)))

    elif data.startswith("dpick:"):
        parts = data.split(":")
        if len(parts) != 3 or not parts[2].isdigit() or int(parts[2]) >= len(DISTRICTS):
            await show_home(msg, user.id); return
        _, mode, idx = parts
        district = DISTRICTS[int(idx)]
        if mode in ("own", "change"):
            with db() as c:
                c.execute("UPDATE users SET district=?, upazila=NULL, "
                          "union_name=NULL WHERE user_id=?",
                          (district, user.id))
            await ask_upazila(
                msg, context,
                prefix=f"✅ তোমার জেলা: {district} "
                       f"({division_of(district)} বিভাগ)\n"
                       f"এখন থেকে {district} জেলা ও পুরো "
                       f"{division_of(district)} বিভাগের রক্তের খবর পাবে; "
                       "কেউ সারা বাংলাদেশে request পাঠালে তাও পাবে।\n\n")
        elif mode == "search":
            context.user_data["search_district"] = district
            await msg.reply_text(
                f"{district} জেলায় কোন blood group খুঁজছো?",
                reply_markup=group_markup("sgroup"))
        elif mode == "request":
            context.user_data["request_district"] = district
            await ask_request_scope(msg, context)
        elif mode == "news":
            await show_news(msg, "district", district, row)
        else:
            await show_home(msg, user.id)

    elif data == "change_district":
        await msg.reply_text(
            "নতুন বিভাগ select করো, তারপর জেলা:",
            reply_markup=division_select_markup("change"))

    elif data.startswith("divlist:"):
        mode = data.split(":", 1)[1]
        if mode not in ("own", "change", "search", "request", "news"):
            await show_home(msg, user.id); return
        await msg.reply_text(
            "বিভাগ select করো:", reply_markup=division_select_markup(mode))

    elif data.startswith("divsel:"):
        parts = data.split(":")
        division = _division_from_idx(parts[2]) if len(parts) == 3 else None
        if not division or parts[1] not in ("own", "change", "search",
                                            "request", "news"):
            await show_home(msg, user.id); return
        if parts[1] == "news":
            await msg.reply_text(
                f"🗺️ {division} বিভাগের News, নাকি নির্দিষ্ট জেলার?",
                reply_markup=news_division_markup(division))
            return
        await msg.reply_text(
            f"🗺️ {division} বিভাগ — জেলা select করো:",
            reply_markup=district_in_division_markup(parts[1], division))

    elif data == "upazila_skip":
        context.user_data.pop("awaiting", None)
        nxt = context.user_data.pop("upazila_next", "home")
        await ask_union(msg, context, next_step=nxt)

    elif data == "union_skip":
        context.user_data.pop("awaiting", None)
        nxt = context.user_data.pop("union_next", "home")
        await _after_location(msg, context, user.id, nxt)

    elif data == "set_upazila":
        if not row["district"]:
            await show_home(msg, user.id); return
        await ask_upazila(msg, context)

    elif data == "donor":
        context.user_data.pop("location_asked", None)
        context.user_data.pop("photo_asked", None)
        if not row["district"]:
            await show_home(msg, user.id)
            return
        await msg.reply_text("তোমার blood group কোনটি?",
                                   reply_markup=group_markup("dgroup"))

    elif data.startswith("dgroup:"):
        _i = data.split(":")[1]
        if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
            await show_home(msg, user.id); return
        group = BLOOD_GROUPS[int(_i)]
        with db() as c:
            c.execute("UPDATE users SET blood_group=?, is_donor=1 "
                      "WHERE user_id=?", (group, user.id))
        context.user_data["awaiting"] = "phone"
        await msg.reply_text(
            f"Blood group: {group} ✅\nতোমার mobile number লিখে পাঠাও "
            "(donor খুঁজলে মানুষ যোগাযোগ করতে পারবে), অথবা Skip করো।",
            reply_markup=InlineKeyboardMarkup([[
                InlineKeyboardButton("⏭️ Skip", callback_data="phone_skip")]]))

    elif data.startswith("photo_skip:"):
        kind = data.split(":", 1)[1]
        if kind == "donor":
            await _finish_donor_registration(msg, context, user.id)
        elif kind == "request":
            await _finish_request(msg, context, user)
        else:
            context.user_data.pop("awaiting", None)
            await show_home(msg, user.id)

    elif data == "phone_skip":
        context.user_data.pop("awaiting", None)
        await ask_last_donation(msg, context)

    elif data == "donation_skip":
        context.user_data.pop("awaiting", None)
        await ask_reg_field(msg, context, 0)

    elif data.startswith("reg_skip:"):
        key = data.split(":", 1)[1]
        if key not in REG_KEYS:
            await show_home(msg, user.id); return
        if key == "address":  # full address is required, cannot skip
            await ask_reg_field(
                msg, context, REG_KEYS.index(key),
                prefix="📍 সম্পূর্ণ ঠিকানা বাধ্যতামূলক — Skip করা যাবে না। "
                       "ইউনিয়ন না থাকলে বিভাগ/জেলা/উপজেলা লিখলেই "
                       "যথেষ্ট।\n\n")
            return
        await ask_reg_field(msg, context, REG_KEYS.index(key) + 1)

    elif data == "search":
        await msg.reply_text(
            "কোন বিভাগে donor খুঁজছো? আগে বিভাগ, তারপর জেলা:",
            reply_markup=division_select_markup("search"))

    elif data.startswith("sgroup:"):
        _i = data.split(":")[1]
        if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
            await show_home(msg, user.id); return
        group = BLOOD_GROUPS[int(_i)]
        district = context.user_data.pop("search_district", row["district"])
        if not district:
            await show_home(msg, user.id); return
        division = division_of(district)
        with db() as c:
            donors = c.execute(
                "SELECT * FROM users WHERE district=? "
                "AND blood_group=? AND is_donor=1 LIMIT 20",
                (district, group)).fetchall()
            div_donors = []
            if not donors:
                # Fallback: same division, other districts.
                marks = ",".join("?" * len(DIVISIONS[division]))
                div_donors = c.execute(
                    f"SELECT * FROM users WHERE district IN ({marks}) "
                    "AND district!=? AND blood_group=? AND is_donor=1 "
                    "ORDER BY district LIMIT 20",
                    (*DIVISIONS[division], district, group)).fetchall()
        if donors:
            lines = [f"🩸 {district} — {group} donor ({len(donors)} জন):"]
            lines += [donor_line(d, group) for d in donors]
            text = "\n".join(lines)
        elif div_donors:
            lines = [f"{district} জেলায় {group} donor এখনো register করেনি।",
                     f"তবে {division} বিভাগের অন্য জেলায় {group} donor "
                     f"আছে ({len(div_donors)} জন):"]
            lines += [donor_line(d, group) for d in div_donors]
            lines.append("🚨 চাইলে রক্ত দরকার button দিয়ে পুরো বিভাগে "
                         "request-ও পাঠাতে পারো।")
            text = "\n".join(lines)
        else:
            text = (f"{district} জেলা ও {division} বিভাগে {group} donor "
                    "এখনো register করেনি। 🚨 রক্ত দরকার button দিয়ে "
                    "request পাঠাতে পারো — চাইলে সারা বাংলাদেশেও পাঠানো যায়।")
        await reply_long(msg, text, reply_markup=menu())

    elif data == "request":
        if not row["district"]:
            await show_home(msg, user.id)
            return
        await msg.reply_text(
            "কোন জেলায় রক্ত দরকার?",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton(f"📍 আমার জেলা ({row['district']})",
                                      callback_data="request_own")],
                [InlineKeyboardButton("🗺️ অন্য জেলা",
                                      callback_data="request_other")],
            ]))

    elif data == "request_own":
        if not row["district"]:
            await show_home(msg, user.id); return
        context.user_data["request_district"] = row["district"]
        await ask_request_scope(msg, context)

    elif data.startswith("scope:"):
        scope = data.split(":", 1)[1]
        if scope not in ("district", "division", "all") or \
                not context.user_data.get("request_district"):
            await show_home(msg, user.id); return
        context.user_data["request_scope"] = scope
        district = context.user_data["request_district"]
        await msg.reply_text(
            f"খবর যাবে: {scope_label(scope, district)}\n"
            "কোন blood group দরকার?",
            reply_markup=group_markup("rgroup"))

    elif data == "request_other":
        await msg.reply_text(
            "বিভাগ select করো, তারপর জেলা:",
            reply_markup=division_select_markup("request"))

    elif data.startswith("rgroup:"):
        _i = data.split(":")[1]
        if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
            await show_home(msg, user.id); return
        context.user_data["request_group"] = BLOOD_GROUPS[int(_i)]
        await msg.reply_text(
            "এটা কি জরুরি (আজই লাগবে)?",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🚨 হ্যাঁ, জরুরি", callback_data="emg:1")],
                [InlineKeyboardButton("সাধারণ request", callback_data="emg:0")],
            ]))

    elif data.startswith("emg:"):
        if not context.user_data.get("request_district") or not context.user_data.get("request_group"):
            await show_home(msg, user.id); return
        context.user_data["request_emergency"] = 1 if data.split(":")[1] == "1" else 0
        context.user_data["awaiting"] = "request_details"
        await msg.reply_text(
            "হাসপাতালের নাম, কখন লাগবে, যোগাযোগের number — সব লিখে পাঠাও।\n"
            f"নোট: এই request {REQUEST_EXPIRY_HOURS} ঘণ্টা পর মেয়াদ শেষ ধরা হবে।")

    elif data == "all_posts":
        with db() as c:
            posts = c.execute(
                "SELECT district, blood_group, details, created, emergency, "
                "scope FROM requests WHERE created >= ? "
                "ORDER BY emergency DESC, id DESC LIMIT 10",
                ((datetime.now(timezone.utc)
                  - timedelta(hours=REQUEST_EXPIRY_HOURS)).isoformat(),)).fetchall()
        if not posts:
            text = "এখনো কোনো জেলায় রক্তের পোস্ট আসেনি।"
        else:
            lines = [f"🌍 সব জেলার রক্তের পোস্ট (শেষ {REQUEST_EXPIRY_HOURS} ঘণ্টা, জরুরি আগে):"]
            for p in posts:
                when = (p["created"] or "")[:16].replace("T", " ")
                lines.append(
                    f"\n{'🚨 জরুরি ' if p['emergency'] else ''}{p['district']} "
                    f"({division_of(p['district'])} বিভাগ) — {p['blood_group']}\n"
                    f"খবর পাঠানো হয়েছে: "
                    f"{scope_label(_col(p, 'scope') or 'district', p['district'])}\n"
                    f"{p['details']}\n🕐 {when}")
            text = "\n".join(lines)
        await reply_long(msg, text, reply_markup=menu())

    elif data == "donors":
        rows = [[InlineKeyboardButton("সব group", callback_data="donors_all")]]
        for i in range(0, len(BLOOD_GROUPS), 4):
            rows.append([InlineKeyboardButton(
                g, callback_data=f"donors_group:{i + j}")
                for j, g in enumerate(BLOOD_GROUPS[i:i + 4])])
        await msg.reply_text(
            "🩸 কে কে রক্ত দিতে চায় — কোন blood group দেখবে?",
            reply_markup=InlineKeyboardMarkup(rows))

    elif data == "donors_all" or data.startswith("donors_group:"):
        if data == "donors_all":
            group = None
        else:
            _i = data.split(":")[1]
            if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
                await show_home(msg, user.id); return
            group = BLOOD_GROUPS[int(_i)]
        with db() as c:
            if group:
                donors = c.execute(
                    "SELECT * FROM users WHERE is_donor=1 AND blood_group=? "
                    "ORDER BY district LIMIT 30", (group,)).fetchall()
            else:
                donors = c.execute(
                    "SELECT * FROM users WHERE is_donor=1 "
                    "ORDER BY district LIMIT 30").fetchall()
        if not donors:
            text = "এখনো কেউ donor হিসেবে register করেনি। তুমিই প্রথম হও!"
        else:
            title = f"🩸 রক্ত দিতে চায় ({group or 'সব group'}) — {len(donors)} জন:"
            lines = [title]
            lines += [donor_line(d) for d in donors]
            text = "\n".join(lines)
        await reply_long(msg, text, reply_markup=menu())

    elif data == "division":
        await msg.reply_text(
            "🗺️ কোন বিভাগ দেখবে? (বাংলাদেশের ৮টি বিভাগ)",
            reply_markup=division_markup())

    elif data.startswith("divpick:"):
        division = _division_from_idx(data.split(":", 1)[1])
        if not division:
            await show_home(msg, user.id); return
        idx = DIVISION_NAMES.index(division)
        districts = DIVISIONS[division]
        marks = ",".join("?" * len(districts))
        with db() as c:
            n_donors = c.execute(
                f"SELECT COUNT(*) n FROM users WHERE is_donor=1 "
                f"AND district IN ({marks})", districts).fetchone()["n"]
            n_users = c.execute(
                f"SELECT COUNT(*) n FROM users WHERE activated=1 "
                f"AND district IN ({marks})", districts).fetchone()["n"]
        await msg.reply_text(
            f"🗺️ {division} বিভাগ ({len(districts)} জেলা)\n"
            f"জেলাসমূহ: {', '.join(districts)}\n"
            f"📊 Donor: {n_donors} জন | User: {n_users} জন",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🩸 এই বিভাগের donor",
                                      callback_data=f"divdonors:{idx}")],
                [InlineKeyboardButton("🔎 এই বিভাগে donor খুঁজো",
                                      callback_data=f"divsearch:{idx}")],
                [InlineKeyboardButton("🌍 এই বিভাগের রক্তের পোস্ট",
                                      callback_data=f"divposts:{idx}")],
                [InlineKeyboardButton("🗺️ অন্য বিভাগ",
                                      callback_data="division")],
            ]))

    elif data.startswith("divdonors:"):
        division = _division_from_idx(data.split(":", 1)[1])
        if not division:
            await show_home(msg, user.id); return
        districts = DIVISIONS[division]
        marks = ",".join("?" * len(districts))
        with db() as c:
            donors = c.execute(
                f"SELECT * FROM users WHERE is_donor=1 "
                f"AND district IN ({marks}) ORDER BY district LIMIT 30",
                districts).fetchall()
        if not donors:
            text = f"{division} বিভাগে এখনো কেউ donor হিসেবে register করেনি।"
        else:
            lines = [f"🩸 {division} বিভাগের donor ({len(donors)} জন):"]
            lines += [donor_line(d) for d in donors]
            text = "\n".join(lines)
        await reply_long(msg, text, reply_markup=menu())

    elif data.startswith("divsearch:"):
        division = _division_from_idx(data.split(":", 1)[1])
        if not division:
            await show_home(msg, user.id); return
        idx = DIVISION_NAMES.index(division)
        rows = []
        for i in range(0, len(BLOOD_GROUPS), 4):
            rows.append([InlineKeyboardButton(
                g, callback_data=f"divsgroup:{idx}:{i + j}")
                for j, g in enumerate(BLOOD_GROUPS[i:i + 4])])
        await msg.reply_text(
            f"{division} বিভাগে কোন blood group খুঁজছো?",
            reply_markup=InlineKeyboardMarkup(rows))

    elif data.startswith("divsgroup:"):
        parts = data.split(":")
        division = _division_from_idx(parts[1]) if len(parts) == 3 else None
        if not division or not parts[2].isdigit() or \
                int(parts[2]) >= len(BLOOD_GROUPS):
            await show_home(msg, user.id); return
        group = BLOOD_GROUPS[int(parts[2])]
        districts = DIVISIONS[division]
        marks = ",".join("?" * len(districts))
        with db() as c:
            donors = c.execute(
                f"SELECT * FROM users WHERE is_donor=1 AND blood_group=? "
                f"AND district IN ({marks}) ORDER BY district LIMIT 20",
                (group, *districts)).fetchall()
        if not donors:
            text = (f"{division} বিভাগে {group} donor এখনো register করেনি। "
                    "🚨 রক্ত দরকার button দিয়ে request পাঠাতে পারো।")
        else:
            lines = [f"🩸 {division} বিভাগ — {group} donor "
                     f"({len(donors)} জন):"]
            lines += [donor_line(d, group) for d in donors]
            text = "\n".join(lines)
        await reply_long(msg, text, reply_markup=menu())

    elif data.startswith("divposts:"):
        division = _division_from_idx(data.split(":", 1)[1])
        if not division:
            await show_home(msg, user.id); return
        districts = DIVISIONS[division]
        marks = ",".join("?" * len(districts))
        with db() as c:
            posts = c.execute(
                f"SELECT district, blood_group, details, created, "
                f"emergency, scope FROM requests WHERE created >= ? AND "
                f"(district IN ({marks}) OR scope='all') "
                f"ORDER BY emergency DESC, id DESC LIMIT 10",
                ((datetime.now(timezone.utc)
                  - timedelta(hours=REQUEST_EXPIRY_HOURS)).isoformat(),
                 *districts)).fetchall()
        if not posts:
            text = f"{division} বিভাগে এখনো রক্তের পোস্ট আসেনি।"
        else:
            lines = [f"🌍 {division} বিভাগের রক্তের পোস্ট "
                     f"(শেষ {REQUEST_EXPIRY_HOURS} ঘণ্টা, জরুরি আগে):"]
            for post in posts:
                when = (post["created"] or "")[:16].replace("T", " ")
                lines.append(
                    f"\n{'🚨 জরুরি ' if post['emergency'] else ''}"
                    f"{post['district']} — {post['blood_group']}\n"
                    f"খবর পাঠানো হয়েছে: "
                    f"{scope_label(_col(post, 'scope') or 'district', post['district'])}\n"
                    f"{post['details']}\n🕐 {when}")
            text = "\n".join(lines)
        await reply_long(msg, text, reply_markup=menu())

    elif data == "invite":
        me = await context.bot.get_me()
        count = row["referrals"] or 0
        await msg.reply_text(
            f"👥 তোমার invite link:\nhttps://t.me/{me.username}?start=ref_{user.id}\n\n"
            f"এই link দিয়ে এখন পর্যন্ত {count} জন join করেছে।\n"
            "বন্ধুদের পাঠাও — যত donor বাড়বে, তত প্রাণ বাঁচবে।",
            reply_markup=menu())

    elif data == "help":
        await msg.reply_text(
            "ℹ️ সাহায্য / নিয়ম\n\n"
            "1️⃣ নিজের জেলা select করো — নিজের জেলার রক্তের খবর পাবে।\n"
            "2️⃣ Donor register করলে তোমার blood group ও জেলা list-এ থাকবে।\n"
            "3️⃣ রক্ত দরকার হলে Request পাঠাও — খবর নিজের জেলা + পুরো "
            "বিভাগে যায়, চাইলে সারা বাংলাদেশেও পাঠানো যায়। "
            "জেলার মানুষ 'তোমার জেলার request' আর বিভাগের অন্য জেলার "
            "মানুষ 'তোমার বিভাগের request' label-এ খবর পায়, কেউ "
            "duplicate পায় না।\n"
            "🗺️ বিভাগ অনুযায়ী button-এ ৮টি বিভাগের donor ও পোস্ট দেখা যায়। "
            "নিজের জেলায় donor না থাকলে বিভাগের donor দেখানো হয়।\n"
            "4️⃣ দুইবার রক্তদানের মাঝে অন্তত ৩ মাস ব্যবধান রাখো।\n"
            f"5️⃣ Request-এর মেয়াদ {REQUEST_EXPIRY_HOURS} ঘণ্টা।\n\n"
            "⚠️ নিরাপত্তা:\n"
            "• রক্তের জন্য কাউকে টাকা দিও না / নিও না — রক্তদান সম্পূর্ণ ফ্রি।\n"
            "• হাসপাতালে গিয়ে রোগী ও কাগজ যাচাই করে তারপর রক্ত দাও।\n"
            "• অপরিচিত জায়গায় একা যেও না, পরিচিত কাউকে জানিয়ে যাও।\n"
            "• নিজের phone number শুধু প্রয়োজনে শেয়ার করো।\n"
            "• Donor register-এ যেসব যোগাযোগের তথ্য দেবে (নাম, Gmail, "
            "WhatsApp, Telegram, ঠিকানা, Facebook) সেগুলো donor list-এ "
            "রক্ত খোঁজা মানুষেরা দেখতে পাবে — যেটা দিতে চাও না সেটা Skip করো।",
            reply_markup=menu())

    elif data == "profile":
        def _v(k):
            return _col(row, k) or "দেওয়া হয়নি"
        wa_link = _wa_link(_col(row, "whatsapp"))
        await msg.reply_text(
            f"👤 {_col(row, 'full_name') or row['name']}\n"
            f"📍 জেলা: {row['district'] or 'select করা হয়নি'}"
            + (f" ({division_of(row['district'])} বিভাগ)"
               if row['district'] else "") + "\n"
            f"🩸 Blood group: {row['blood_group'] or 'দেওয়া হয়নি'}\n"
            f"Donor: {'হ্যাঁ ✅' if row['is_donor'] else 'না'}\n"
            f"📱 Phone: {_v('phone')}\n"
            f"💬 WhatsApp: {_v('whatsapp')}"
            + (f" ({wa_link})" if wa_link else "") + "\n"
            f"✈️ Telegram: {_v('telegram_contact')}\n"
            f"✉️ Gmail: {_v('gmail')}\n"
            f"📘 Facebook: {_v('facebook')}\n"
            f"🖼️ ছবি: {'দেওয়া আছে ✅' if (_col(row, 'photo_file_id') or _col(row, 'photo_url')) else 'দেওয়া হয়নি'}\n"
            f"🏘️ উপজেলা: {_v('upazila')}\n"
            f"🏡 ইউনিয়ন: {_v('union_name')}\n"
            f"🏠 সম্পূর্ণ ঠিকানা: {_v('address')}\n"
            f"🕐 কবে free: {_v('availability')}\n"
            f"🗓️ শেষ রক্তদান: {(row['last_donation'] or 'দেওয়া হয়নি')[:10]}\n"
            f"{eligibility(row['last_donation'])[1]}\n"
            f"👥 Invite করেছে: {row['referrals'] or 0} জন",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("🏘️ উপজেলা/ইউনিয়ন দাও/বদলাও",
                                       callback_data="set_upazila")]]
                + menu().inline_keyboard))
    else:
        await show_home(msg, user.id)


NEWS_QUERIES = ["Bangladesh blood donation", "রক্তদান বাংলাদেশ",
                "blood donor Bangladesh", "রক্তদাতা বাংলাদেশ"]


def _news_queries(scope, name):
    if scope == "district" and name:
        return [f"{name} রক্তদান", f"{name} blood donation",
                f"{name} রক্তদাতা"]
    if scope == "division" and name:
        return [f"{name} বিভাগ রক্তদান", f"{name} division blood donation",
                f"{name} রক্তদাতা"]
    return NEWS_QUERIES


def _news_tag(scope, name):
    return "all" if scope == "all" or not name else f"{scope}:{name}"


def _fetch_news_sync(scope="all", name=None):
    """Google News RSS: title + link + date only, no personal data."""
    tag = _news_tag(scope, name)
    with db() as c:  # cache: don't hammer Google News on every tap
        row = c.execute("SELECT MAX(fetched) f FROM news_items WHERE scope=?",
                        (tag,)).fetchone()
        c.execute("DELETE FROM news_items WHERE published < ?",
                  ((datetime.now(timezone.utc) - timedelta(days=90)).isoformat(),))
    if row and row["f"]:
        try:
            if datetime.now(timezone.utc) - datetime.fromisoformat(row["f"]) \
                    < timedelta(minutes=30):
                return 0
        except ValueError:
            pass
    added = 0
    for query in _news_queries(scope, name):
        url = ("https://news.google.com/rss/search?q=" +
               urllib.parse.quote(query) + "&hl=bn&gl=BD&ceid=BD:bn")
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                root = ET.fromstring(resp.read())
        except Exception:
            continue
        with db() as c:
            for item in root.iter("item"):
                title = (item.findtext("title") or "").strip()
                link = (item.findtext("link") or "").strip()
                pub = (item.findtext("pubDate") or "").strip()
                if not title or not link.startswith("http"):
                    continue
                try:
                    published = parsedate_to_datetime(pub).astimezone(
                        timezone.utc).isoformat()
                except Exception:
                    published = datetime.now(timezone.utc).isoformat()
                cur = c.execute(
                    "INSERT OR IGNORE INTO news_items"
                    "(link,scope,title,published,fetched) VALUES(?,?,?,?,?)",
                    (link, tag, title[:300], published,
                     datetime.now(timezone.utc).isoformat()))
                added += cur.rowcount
    return added


async def refresh_news(context=None, scope="all", name=None):
    return await asyncio.to_thread(_fetch_news_sync, scope, name)


def news_scope_markup(row=None):
    district = row["district"] if row is not None else None
    rows = []
    if district:
        rows.append([
            InlineKeyboardButton(f"📍 আমার জেলা ({district})",
                                 callback_data="news:my_district"),
            InlineKeyboardButton(
                f"🗺️ আমার বিভাগ ({division_of(district)})",
                callback_data="news:my_division")])
    rows.append([
        InlineKeyboardButton("🌍 সারা দেশ", callback_data="news:all"),
        InlineKeyboardButton("🔎 জেলা বেছে নাও", callback_data="news:choose")])
    return InlineKeyboardMarkup(rows + menu().inline_keyboard)


def news_division_markup(division):
    rows = [[InlineKeyboardButton(
        f"🗺️ পুরো {division} বিভাগের News",
        callback_data=f"news:division:{DIVISION_NAMES.index(division)}")]]
    chunk = DIVISIONS[division]
    for i in range(0, len(chunk), 3):
        rows.append([InlineKeyboardButton(
            name, callback_data=f"dpick:news:{DISTRICTS.index(name)}")
            for name in chunk[i:i + 3]])
    rows.append([InlineKeyboardButton("⬅️ অন্য বিভাগ",
                                      callback_data="divlist:news")])
    return InlineKeyboardMarkup(rows)


async def show_news_menu(message, row=None):
    await message.reply_text(
        "📰 রক্তদান News — কোন এলাকার খবর দেখবে?\n"
        "নিজের জেলা/বিভাগ, সারা দেশ, অথবা অন্য জেলা বেছে নাও:",
        reply_markup=news_scope_markup(row))


async def show_news(message, scope="all", name=None, row=None):
    try:
        await refresh_news(scope=scope, name=name)
    except Exception:
        pass
    tag = _news_tag(scope, name)
    with db() as c:
        rows = c.execute(
            "SELECT * FROM news_items WHERE scope=? "
            "ORDER BY published DESC LIMIT 10", (tag,)).fetchall()
    if scope == "district":
        label = f"{name} জেলার রক্তদান News"
    elif scope == "division":
        label = f"{name} বিভাগের রক্তদান News"
    else:
        label = "সারা দেশের রক্তদান News"
    if not rows:
        await message.reply_text(
            f"📰 {label} এখন পাওয়া যায়নি।\n"
            "সারা দেশের News দেখো, অথবা পরে আবার চেষ্টা করো।",
            reply_markup=news_scope_markup(row))
        return
    lines = [f"📰 {label} (সর্বশেষ)\n"]
    for i, r in enumerate(rows, 1):
        lines.append(f"{i}. {r['title']}\n   {(r['published'] or '')[:10]}"
                     f"\n   {r['link']}")
    await reply_long(message, "\n\n".join(lines),
                     reply_markup=news_scope_markup(row))


class _FakeQuery:
    """Route reply-keyboard taps / commands through on_button logic."""
    def __init__(self, data, user, message):
        self.data, self.from_user, self.message = data, user, message
    async def answer(self):
        pass


async def _dispatch(update, context, data):
    ensure_user(update.effective_user)
    q = _FakeQuery(data, update.effective_user, update.message)
    await on_button(type("U", (), {"callback_query": q})(), context)


def _command(data):
    async def handler(update, context):
        await _dispatch(update, context, data)
    return handler


# ---------- Sync API (website <-> Telegram bot, same DB) ----------
# GET  /api/donors?district=&division=&blood_group=&limit=
# GET  /api/requests?district=&division=&blood_group=&limit=
# POST /api/donors    {consent:true, full_name, district, blood_group,
#                      address, phone/whatsapp/telegram_contact/gmail/
#                      facebook, upazila, union_name, availability,
#                      last_donation, photo_url (optional, https only)}
# POST /api/requests  {district, blood_group, details, emergency, scope,
#                      contact_name, contact_phone, ...,
#                      photo_url (optional, https only)}
# Lists return photo_url (null when none). Telegram photo file_ids are
# internal only and never exposed via the API.
# Only donor-consented public fields are exposed; no tokens/IDs of
# Telegram accounts beyond the public username a donor already shows
# in the bot donor list.

def _public_donor(d):
    tg = _col(d, "telegram_contact")
    if not tg and d["username"]:
        tg = "@" + d["username"]
    ready, note = eligibility(_col(d, "last_donation"))
    return {
        "name": _col(d, "full_name") or d["name"],
        "blood_group": d["blood_group"], "district": d["district"],
        "division": division_of(d["district"]),
        "upazila": _col(d, "upazila"), "union": _col(d, "union_name"),
        "phone": d["phone"], "whatsapp": _col(d, "whatsapp"),
        "whatsapp_link": _wa_link(_col(d, "whatsapp") or d["phone"]),
        "telegram": tg, "gmail": _col(d, "gmail"),
        "facebook": _col(d, "facebook"), "address": _col(d, "address"),
        "availability": _col(d, "availability"),
        "last_donation": _col(d, "last_donation"),
        "photo_url": _col(d, "photo_url"),
        "eligible": ready, "eligibility_note": note,
        "source": _col(d, "source") or "telegram",
    }


def api_list_donors(params):
    q = "SELECT * FROM users WHERE is_donor=1 AND district IS NOT NULL"
    args = []
    if params.get("district") in DISTRICTS:
        q += " AND district=?"; args.append(params["district"])
    elif params.get("division") in DIVISIONS:
        marks = ",".join("?" * len(DIVISIONS[params["division"]]))
        q += f" AND district IN ({marks})"
        args += DIVISIONS[params["division"]]
    if params.get("blood_group") in BLOOD_GROUPS:
        q += " AND blood_group=?"; args.append(params["blood_group"])
    limit = min(max(int(params.get("limit") or 200), 1), 500) \
        if str(params.get("limit") or "").isdigit() else 200
    with db() as c:
        rows = c.execute(q + " ORDER BY district, full_name LIMIT ?",
                         (*args, limit)).fetchall()
    return {"ok": True, "count": len(rows),
            "donors": [_public_donor(r) for r in rows]}


def api_list_requests(params):
    cutoff = (datetime.now(timezone.utc)
              - timedelta(hours=REQUEST_EXPIRY_HOURS)).isoformat()
    q = "SELECT * FROM requests WHERE created>=?"
    args = [cutoff]
    if params.get("district") in DISTRICTS:
        q += " AND district=?"; args.append(params["district"])
    elif params.get("division") in DIVISIONS:
        q += " AND division=?"; args.append(params["division"])
    if params.get("blood_group") in BLOOD_GROUPS:
        q += " AND blood_group=?"; args.append(params["blood_group"])
    limit = min(max(int(params.get("limit") or 100), 1), 500) \
        if str(params.get("limit") or "").isdigit() else 100
    with db() as c:
        rows = c.execute(q + " ORDER BY emergency DESC, created DESC "
                         "LIMIT ?", (*args, limit)).fetchall()
    return {"ok": True, "count": len(rows), "requests": [{
        "id": r["id"], "district": r["district"],
        "division": _col(r, "division") or division_of(r["district"]),
        "blood_group": r["blood_group"], "details": r["details"],
        "emergency": bool(_col(r, "emergency")),
        "scope": _col(r, "scope") or "division",
        "created": r["created"], "source": _col(r, "source") or "telegram",
        "contact_name": _col(r, "contact_name"),
        "contact_phone": _col(r, "contact_phone"),
        "contact_whatsapp": _col(r, "contact_whatsapp"),
        "contact_telegram": _col(r, "contact_telegram"),
        "photo_url": _col(r, "photo_url"),
    } for r in rows]}


def _clean(v, n=300):
    return str(v).strip()[:n] if v is not None else ""


def api_create_donor(data):
    if not isinstance(data, dict):
        return 400, {"ok": False, "error": "JSON object required"}
    if data.get("consent") is not True:
        return 400, {"ok": False, "error":
                     "consent=true required: donor must agree that the "
                     "given contact details are shown publicly"}
    name = _clean(data.get("full_name") or data.get("name"), 100)
    district = _clean(data.get("district"), 50)
    group = _clean(data.get("blood_group"), 5).upper()
    if len(name) < 2:
        return 400, {"ok": False, "error": "full_name required"}
    if district not in DISTRICTS:
        return 400, {"ok": False, "error": "valid district required"}
    if group not in BLOOD_GROUPS:
        return 400, {"ok": False, "error": "valid blood_group required"}
    fields = {}
    for key in ("gmail", "whatsapp", "telegram_contact", "address",
                "availability", "facebook"):
        raw = _clean(data.get(key))
        if raw:
            ok, value, err = _validate_field(key, raw)
            if not ok:
                return 400, {"ok": False, "error": f"{key}: invalid"}
            fields[key] = value
    if not fields.get("address"):
        return 400, {"ok": False, "error": "address required"}
    phone = "".join(ch for ch in _clean(data.get("phone"), 30)
                    if ch.isdigit() or ch == "+")
    if phone and len("".join(ch for ch in phone if ch.isdigit())) < 10:
        return 400, {"ok": False, "error": "phone: invalid"}
    if not (phone or fields.get("whatsapp") or fields.get("gmail")
            or fields.get("telegram_contact") or fields.get("facebook")):
        return 400, {"ok": False, "error":
                     "at least one contact (phone/whatsapp/telegram/"
                     "gmail/facebook) required"}
    last = _clean(data.get("last_donation"), 30) or None
    if last:
        try:
            last = datetime.fromisoformat(last).replace(
                tzinfo=timezone.utc).isoformat()
        except ValueError:
            return 400, {"ok": False, "error": "last_donation: use YYYY-MM-DD"}
        if datetime.fromisoformat(last) > datetime.now(timezone.utc):
            return 400, {"ok": False,
                         "error": "last_donation cannot be in the future"}
    ok_photo, photo_url = _validate_photo_url(data.get("photo_url"))
    if not ok_photo:
        return 400, {"ok": False,
                     "error": "photo_url: must be an https URL"}
    if photo_url:
        fields["photo_url"] = photo_url
    upazila = _clean(data.get("upazila"), 100) or None
    union = _clean(data.get("union_name") or data.get("union"), 100) or None
    now = datetime.now(timezone.utc).isoformat()
    with db() as c:
        # Same person re-registering from website: update, don't duplicate.
        row = None
        if phone:
            row = c.execute("SELECT user_id FROM users WHERE phone=?",
                            (phone,)).fetchone()
        if row is None and fields.get("gmail"):
            row = c.execute("SELECT user_id FROM users WHERE gmail=?",
                            (fields["gmail"],)).fetchone()
        if row is not None and row["user_id"] > 0:
            # A Telegram-registered donor cannot be overwritten from the
            # public website API by anyone who knows their phone/gmail.
            return 409, {"ok": False, "error":
                         "this phone/gmail is already registered via "
                         "Telegram; update it in the bot"}
        if row is not None:
            uid = row["user_id"]
            c.execute(
                "UPDATE users SET full_name=?, district=?, blood_group=?, "
                "phone=COALESCE(NULLIF(?,''),phone), is_donor=1, "
                "activated=1, consent=1, upazila=?, union_name=?, "
                "last_donation=COALESCE(?,last_donation) WHERE user_id=?",
                (name, district, group, phone, upazila, union, last, uid))
        else:
            uid = -int(time.time() * 1000)  # website donor, no Telegram id
            while c.execute("SELECT 1 FROM users WHERE user_id=?",
                            (uid,)).fetchone():
                uid -= 1
            c.execute(
                "INSERT INTO users(user_id,name,full_name,district,"
                "blood_group,phone,is_donor,activated,created,upazila,"
                "union_name,last_donation,source,consent) "
                "VALUES(?,?,?,?,?,?,1,1,?,?,?,?,?,1)",
                (uid, name, name, district, group, phone or None, now,
                 upazila, union, last, "website"))
        for key, value in fields.items():
            c.execute(f"UPDATE users SET {key}=? WHERE user_id=?",
                      (value, uid))
        donor = c.execute("SELECT * FROM users WHERE user_id=?",
                          (uid,)).fetchone()
    return 201, {"ok": True, "donor": _public_donor(donor), "_uid": uid}


def api_create_request(data):
    if not isinstance(data, dict):
        return 400, {"ok": False, "error": "JSON object required"}
    district = _clean(data.get("district"), 50)
    group = _clean(data.get("blood_group"), 5).upper()
    details = _clean(data.get("details"), 1000)
    scope = _clean(data.get("scope"), 20) or "division"
    if district not in DISTRICTS:
        return 400, {"ok": False, "error": "valid district required"}
    if group not in BLOOD_GROUPS:
        return 400, {"ok": False, "error": "valid blood_group required"}
    if len(details) < 5:
        return 400, {"ok": False, "error": "details required"}
    if scope not in ("division", "all"):
        scope = "division"
    ok_photo, photo_url = _validate_photo_url(data.get("photo_url"))
    if not ok_photo:
        return 400, {"ok": False,
                     "error": "photo_url: must be an https URL"}
    division = division_of(district)
    now = datetime.now(timezone.utc).isoformat()
    phone = _clean(data.get("contact_phone"), 30)
    with db() as c:
        if phone:  # same phone + same details within 6h = duplicate spam
            dup = c.execute(
                "SELECT id FROM requests WHERE contact_phone=? AND "
                "details=? AND created>=?",
                (phone, details,
                 (datetime.now(timezone.utc) - timedelta(hours=6)).isoformat())
            ).fetchone()
            if dup:
                return 409, {"ok": False,
                             "error": "duplicate request already posted"}
        cur = c.execute(
            "INSERT INTO requests(user_id,district,blood_group,details,"
            "created,emergency,scope,division,source,contact_name,"
            "contact_phone,contact_whatsapp,contact_telegram,photo_url) "
            "VALUES(0,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (district, group, details, now,
             1 if data.get("emergency") else 0, scope, division, "website",
             _clean(data.get("contact_name"), 100) or None,
             _clean(data.get("contact_phone"), 30) or None,
             _clean(data.get("contact_whatsapp"), 30) or None,
             _clean(data.get("contact_telegram"), 100) or None,
             photo_url))
        rid = cur.lastrowid
        if scope == "all":
            targets = c.execute(
                "SELECT user_id,district FROM users WHERE activated=1 "
                "AND user_id>0").fetchall()
        else:
            marks = ",".join("?" * len(DIVISIONS[division]))
            targets = c.execute(
                f"SELECT user_id,district FROM users WHERE district IN "
                f"({marks}) AND activated=1 AND user_id>0",
                DIVISIONS[division]).fetchall()
    return 201, {"ok": True, "id": rid, "district": district,
                 "division": division, "blood_group": group,
                 "scope": scope, "photo_url": photo_url, "_targets": [
                     (t["user_id"], t["district"]) for t in targets]}


async def _notify_website_request(app, result, data):
    _contact0 = (_clean(data.get("contact_name"), 100)
                 or _clean(data.get("contact_phone"), 30) or "website")
    if data.get("contact_phone"):
        _contact0 += f" 📱 {data['contact_phone']}"
    await auto_post(app.bot, "blood_request", request_post_text(
        result["district"], result["blood_group"],
        _clean(data.get("details"), 1000), bool(data.get("emergency")),
        _contact0, source="website"), photo=result.get("photo_url"),
        poster={"kind": "blood_request",
                "blood_group": result["blood_group"],
                "district": result["district"],
                "emergency": bool(data.get("emergency"))})
    contact = (_clean(data.get("contact_name"), 100)
               or _clean(data.get("contact_phone"), 30) or "website")
    if data.get("contact_phone"):
        contact += f" 📱 {data['contact_phone']}"
    for uid, rdistrict in result.pop("_targets", []):
        try:
            await app.bot.send_message(
                uid,
                f"{'🚨 জরুরি! ' if data.get('emergency') else ''}"
                f"রক্ত দরকার! (website থেকে)\n"
                f"{recipient_label(rdistrict, result['district'])}\n"
                f"জেলা: {result['district']} ({result['division']} বিভাগ)\n"
                f"Blood group: {result['blood_group']}\n"
                f"বিবরণ: {_clean(data.get('details'), 1000)}\n"
                f"যোগাযোগ: {contact}\n"
                "⚠️ টাকা লেনদেন করো না, হাসপাতালে যাচাই করে রক্ত দাও।")
        except Exception:
            pass


_RATE = {}  # ip -> [timestamps]; simple in-memory anti-spam


def _rate_ok(ip, bucket, limit, window):
    now = time.time()
    hits = [t for t in _RATE.get((ip, bucket), []) if now - t < window]
    if len(hits) >= limit:
        _RATE[(ip, bucket)] = hits
        return False
    hits.append(now)
    _RATE[(ip, bucket)] = hits
    if len(_RATE) > 5000:
        _RATE.clear()
    return True


WEBHOOK_SECRET = secrets.token_urlsafe(32)


def website_html():
    """Public Bangla website served at GET / by the same Tornado app.

    Same-origin fetch to /api/donors and /api/requests, so website and
    Telegram bot share one database: a donor/request added anywhere
    appears everywhere. District/group options come from DISTRICTS /
    DIVISIONS / BLOOD_GROUPS above (single source of truth).
    """
    district_opts = "".join(
        '<optgroup label="%s বিভাগ">%s</optgroup>' % (
            div, "".join('<option value="%s">%s</option>' % (d, d)
                         for d in ds))
        for div, ds in DIVISIONS.items())
    group_opts = "".join('<option value="%s">%s</option>' % (g, g)
                         for g in BLOOD_GROUPS)
    fb_page = FACEBOOK_PAGE_URL or \
        "https://www.facebook.com/profile.php?id=61598242071485"
    fb_group = FACEBOOK_GROUP_URL or \
        "https://www.facebook.com/groups/2289694528242632"
    html = """<!DOCTYPE html>
<html lang="bn">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Blood Donor BD — রক্তদাতা খুঁজুন, রক্ত দিন, জীবন বাঁচান</title>
<meta name="description" content="সারা বাংলাদেশের ৬৪ জেলায় রক্তদাতা খুঁজুন, donor হিসেবে register করুন, জরুরি রক্তের request দিন। রক্তের জন্য কখনো টাকা নয়।">
<style>
*{box-sizing:border-box}body{margin:0;font-family:system-ui,'Noto Sans Bengali',sans-serif;background:#fff7f7;color:#2b0a0e;line-height:1.55}
header{background:linear-gradient(135deg,#8f0013,#d90429);color:#fff;padding:28px 16px 22px;text-align:center}
header h1{margin:0;font-size:clamp(28px,6vw,44px)}header p{margin:6px 0 0;font-size:clamp(15px,3.5vw,19px)}
nav{position:sticky;top:0;background:#7a0010;display:flex;flex-wrap:wrap;gap:4px;justify-content:center;padding:8px;z-index:5}
nav a{color:#fff;text-decoration:none;padding:7px 12px;border-radius:20px;font-weight:600;font-size:15px}
nav a:hover{background:rgba(255,255,255,.18)}
main{max-width:980px;margin:0 auto;padding:16px}
.warn{background:#fff;border:2px solid #d90429;border-radius:14px;padding:14px 16px;font-weight:700;text-align:center;margin:6px 0 18px}
section{background:#fff;border:1px solid #f3c2c9;border-radius:16px;padding:18px;margin:0 0 18px;box-shadow:0 2px 10px rgba(160,0,20,.06)}
h2{margin:0 0 12px;color:#a30018;font-size:23px}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:12px}
label{display:block;font-weight:600;font-size:14px;margin:0 0 4px}
input,select,textarea{width:100%;padding:11px;border:1.5px solid #e5a3ad;border-radius:10px;font:inherit;background:#fff}
textarea{min-height:84px;resize:vertical}
button{background:#d90429;color:#fff;border:0;border-radius:12px;padding:13px 20px;font:inherit;font-weight:800;cursor:pointer;width:100%}
button:hover{background:#b00322}button.alt{background:#fff;color:#b00322;border:2px solid #d90429}
.row{display:flex;gap:10px;flex-wrap:wrap}.row>*{flex:1 1 160px}
.check{display:flex;gap:9px;align-items:flex-start;font-weight:600;margin:12px 0}
.check input{width:auto;margin-top:5px;transform:scale(1.25)}
.msg{margin-top:12px;font-weight:700;display:none;padding:11px;border-radius:10px}
.msg.ok{display:block;background:#e7f8ec;color:#116b2c}.msg.err{display:block;background:#fde8ea;color:#9c0016}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:12px;margin-top:12px}
.card{border:1.5px solid #f0b7bf;border-radius:14px;padding:14px;background:#fffafa}
.card.emg{border-color:#d90429;background:#fff0f2}
.badge{display:inline-block;background:#d90429;color:#fff;font-weight:800;border-radius:18px;padding:2px 12px;margin-right:6px}
.badge.soft{background:#ffe1e6;color:#9c0016}
.card img{width:100%;max-height:190px;object-fit:cover;border-radius:10px;margin-bottom:9px}
.card h3{margin:6px 0 4px;font-size:18px}.card p{margin:3px 0;font-size:15px;overflow-wrap:anywhere}
.card a{color:#b00322;font-weight:700}
.empty{color:#7a4a50;padding:10px 2px}
.links{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:10px}
.links a{display:block;text-align:center;text-decoration:none;background:#d90429;color:#fff;font-weight:800;padding:14px;border-radius:12px}
.links a.alt{background:#fff;color:#b00322;border:2px solid #d90429}
footer{text-align:center;padding:22px 14px 34px;color:#7a4a50;font-size:14px}
small.hint{color:#7a4a50}
</style>
</head>
<body>
<header>
<h1>🩸 Blood Donor BD</h1>
<p>রক্তদাতা খুঁজুন • রক্ত দিন • জীবন বাঁচান — সারা বাংলাদেশ, ৬৪ জেলা</p>
</header>
<nav>
<a href="#search">🔎 Donor খুঁজুন</a><a href="#requests">🚨 রক্ত দরকার</a>
<a href="#register">❤️ Donor Register</a><a href="#new-request">📝 Request দিন</a>
<a href="#links">🔗 সব Link</a>
</nav>
<main>
<div class="warn">⚠️ সতর্কবার্তা: রক্তের জন্য কখনো টাকা দেওয়া বা নেওয়া হয় না। কেউ টাকা চাইলে দেবেন না। রক্তদান সম্পূর্ণ স্বেচ্ছায় ও বিনামূল্যে। হাসপাতালে যাচাই করে রক্ত দিন, অজানা জায়গায় একা যাবেন না।</div>

<section id="search">
<h2>🔎 রক্তদাতা খুঁজুন</h2>
<div class="grid">
<div><label for="s-district">জেলা</label><select id="s-district"><option value="">সব জেলা</option>__DISTRICTS__</select></div>
<div><label for="s-group">Blood group</label><select id="s-group"><option value="">সব group</option>__GROUPS__</select></div>
</div>
<div class="row" style="margin-top:12px">
<button type="button" id="s-btn">খুঁজুন</button>
<button type="button" class="alt" id="s-all">সব donor দেখুন</button>
</div>
<div id="donor-list" class="cards"><p class="empty">Donor list load হচ্ছে…</p></div>
</section>

<section id="requests">
<h2>🚨 এখন যাদের রক্ত দরকার</h2>
<div id="request-list" class="cards"><p class="empty">Request list load হচ্ছে…</p></div>
</section>

<section id="register">
<h2>❤️ Donor হিসেবে Register করুন</h2>
<form id="donor-form">
<div class="grid">
<div><label>পুরো নাম *</label><input name="full_name" required minlength="2" autocomplete="name"></div>
<div><label>জেলা *</label><select name="district" required><option value="">জেলা বেছে নিন</option>__DISTRICTS__</select></div>
<div><label>Blood group *</label><select name="blood_group" required><option value="">Group বেছে নিন</option>__GROUPS__</select></div>
<div><label>ফোন নম্বর</label><input name="phone" inputmode="tel" autocomplete="tel" placeholder="01XXXXXXXXX"></div>
<div><label>WhatsApp নম্বর</label><input name="whatsapp" inputmode="tel" placeholder="01XXXXXXXXX"></div>
<div><label>Gmail</label><input name="gmail" type="email" autocomplete="email"></div>
<div><label>Telegram</label><input name="telegram_contact" placeholder="@username বা নম্বর"></div>
<div><label>Facebook link</label><input name="facebook" inputmode="url" placeholder="https://facebook.com/..."></div>
<div><label>উপজেলা</label><input name="upazila"></div>
<div><label>ইউনিয়ন (ঐচ্ছিক)</label><input name="union_name"></div>
<div><label>কখন free থাকেন</label><input name="availability" placeholder="যেমন: শুক্রবার, সন্ধ্যার পর"></div>
<div><label>শেষ রক্তদানের তারিখ</label><input name="last_donation" type="date"></div>
<div><label>ছবির link (ঐচ্ছিক, https)</label><input name="photo_url" inputmode="url" placeholder="https://..."></div>
</div>
<div style="margin-top:12px"><label>সম্পূর্ণ ঠিকানা *</label><textarea name="address" required placeholder="বাসা/গ্রাম, এলাকা, উপজেলা, জেলা"></textarea></div>
<label class="check"><input type="checkbox" name="consent" required><span>আমি রাজি আছি — আমার দেওয়া যোগাযোগের তথ্য রক্ত খোঁজা মানুষের কাছে প্রকাশ্যে দেখানো হবে। *</span></label>
<button type="submit">Donor Register করুন</button>
<div class="msg" id="donor-msg"></div>
</form>
</section>

<section id="new-request">
<h2>📝 রক্তের Request দিন</h2>
<form id="request-form">
<div class="grid">
<div><label>জেলা *</label><select name="district" required><option value="">জেলা বেছে নিন</option>__DISTRICTS__</select></div>
<div><label>Blood group *</label><select name="blood_group" required><option value="">Group বেছে নিন</option>__GROUPS__</select></div>
<div><label>কার কাছে notification যাবে</label><select name="scope">
<option value="division">আমার জেলা + পুরো বিভাগ</option>
<option value="all">সারা বাংলাদেশ</option></select></div>
<div><label>যোগাযোগের নাম</label><input name="contact_name"></div>
<div><label>ফোন নম্বর</label><input name="contact_phone" inputmode="tel" placeholder="01XXXXXXXXX"></div>
<div><label>WhatsApp নম্বর</label><input name="contact_whatsapp" inputmode="tel" placeholder="01XXXXXXXXX"></div>
<div><label>Telegram</label><input name="contact_telegram" placeholder="@username বা নম্বর"></div>
<div><label>ছবির link (ঐচ্ছিক, https)</label><input name="photo_url" inputmode="url" placeholder="https://..."></div>
</div>
<div style="margin-top:12px"><label>বিবরণ *</label><textarea name="details" required minlength="5" maxlength="1000" placeholder="কয় ব্যাগ, কোন হাসপাতাল, কখন লাগবে, রোগীর অবস্থা…"></textarea></div>
<label class="check"><input type="checkbox" name="emergency"><span>🚨 এটা জরুরি (emergency)</span></label>
<button type="submit">Request Post করুন</button>
<div class="msg" id="request-msg"></div>
<small class="hint">Request দিলে Telegram Channel/Group-এ auto-post হবে এবং আপনার জেলা ও বিভাগের donor-দের notification যাবে। Request ৪৮ ঘণ্টা থাকে।</small>
</form>
</section>

<section id="links">
<h2>🔗 আমাদের সব জায়গা — যেকোনো একটায় যোগ দিলেই সব পাবেন</h2>
<div class="links">
<a href="__BOT__">🤖 Telegram Bot</a>
<a href="__TG_GROUP__">👥 Telegram Group</a>
<a href="__TG_CHANNEL__">📢 Telegram Channel</a>
<a class="alt" href="__FB_PAGE__">📘 Facebook Page</a>
<a class="alt" href="__FB_GROUP__">👥 Facebook Group</a>
</div>
</section>
</main>
<footer>Blood Donor BD — রক্তের জন্য কখনো টাকা নয়। নিজের তথ্য নিজে দিন, অন্যের তথ্য অনুমতি ছাড়া দেবেন না।</footer>
<script>
const $=id=>document.getElementById(id);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const line=(label,val)=>val?`<p><b>${label}:</b> ${esc(val)}</p>`:'';
function donorCard(d){
  const contacts=[];
  if(d.phone)contacts.push(`<a href="tel:${esc(d.phone)}">📱 ${esc(d.phone)}</a>`);
  if(d.whatsapp_link)contacts.push(`<a href="${esc(d.whatsapp_link)}" target="_blank" rel="noopener">WhatsApp</a>`);
  if(d.telegram)contacts.push(esc(d.telegram));
  if(d.gmail)contacts.push(`<a href="mailto:${esc(d.gmail)}">${esc(d.gmail)}</a>`);
  if(d.facebook)contacts.push(`<a href="${esc(d.facebook)}" target="_blank" rel="noopener">Facebook</a>`);
  return `<article class="card">${d.photo_url?`<img src="${esc(d.photo_url)}" alt="" loading="lazy">`:''}
  <span class="badge">${esc(d.blood_group)}</span><span class="badge soft">${esc(d.district)} (${esc(d.division)} বিভাগ)</span>
  <h3>${esc(d.name||'রক্তদাতা')}</h3>
  ${line('উপজেলা',[d.upazila,d.union].filter(Boolean).join(', '))}
  ${line('ঠিকানা',d.address)}${line('কখন free',d.availability)}
  ${line('শেষ রক্তদান',d.last_donation)}${line('অবস্থা',d.eligibility_note)}
  <p>${contacts.join(' • ')}</p></article>`;
}
function requestCard(r){
  const contacts=[];
  if(r.contact_name)contacts.push(esc(r.contact_name));
  if(r.contact_phone)contacts.push(`<a href="tel:${esc(r.contact_phone)}">📱 ${esc(r.contact_phone)}</a>`);
  if(r.contact_whatsapp)contacts.push('WhatsApp: '+esc(r.contact_whatsapp));
  if(r.contact_telegram)contacts.push(esc(r.contact_telegram));
  return `<article class="card${r.emergency?' emg':''}">${r.photo_url?`<img src="${esc(r.photo_url)}" alt="" loading="lazy">`:''}
  <span class="badge">${esc(r.blood_group)}</span><span class="badge soft">${esc(r.district)} (${esc(r.division)} বিভাগ)</span>
  ${r.emergency?'<span class="badge">🚨 জরুরি</span>':''}
  <p style="margin-top:8px">${esc(r.details)}</p>
  <p>${contacts.join(' • ')||'যোগাযোগ: Telegram Bot দিয়ে'}</p></article>`;
}
async function loadDonors(){
  const q=new URLSearchParams();
  if($('s-district').value)q.set('district',$('s-district').value);
  if($('s-group').value)q.set('blood_group',$('s-group').value);
  try{
    const r=await fetch('/api/donors?'+q);const j=await r.json();
    $('donor-list').innerHTML=j.donors&&j.donors.length?j.donors.map(donorCard).join('')
      :'<p class="empty">এই খোঁজে এখনো donor নেই। অন্য জেলা/group দিয়ে দেখুন, অথবা নিজে register করুন।</p>';
  }catch(e){$('donor-list').innerHTML='<p class="empty">Donor list load হয়নি, আবার চেষ্টা করুন।</p>';}
}
async function loadRequests(){
  try{
    const r=await fetch('/api/requests');const j=await r.json();
    $('request-list').innerHTML=j.requests&&j.requests.length?j.requests.map(requestCard).join('')
      :'<p class="empty">এখন কোনো সক্রিয় রক্তের request নেই।</p>';
  }catch(e){$('request-list').innerHTML='<p class="empty">Request list load হয়নি, আবার চেষ্টা করুন।</p>';}
}
function showMsg(id,ok,text){const m=$(id);m.className='msg '+(ok?'ok':'err');m.textContent=text;}
async function submitForm(formId,url,msgId,okText,after){
  const form=$(formId);const data={};
  new FormData(form).forEach((v,k)=>{if(String(v).trim()!=='')data[k]=String(v).trim();});
  if(form.elements.consent)data.consent=form.elements.consent.checked===true;
  if(form.elements.emergency)data.emergency=form.elements.emergency.checked===true;
  try{
    const r=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)});
    const j=await r.json().catch(()=>({}));
    if(r.ok&&j.ok){showMsg(msgId,true,okText);form.reset();after&&after();}
    else showMsg(msgId,false,'হয়নি: '+(j.error||'আবার চেষ্টা করুন'));
  }catch(e){showMsg(msgId,false,'Server-এ পৌঁছানো যায়নি, আবার চেষ্টা করুন।');}
}
$('s-btn').addEventListener('click',loadDonors);
$('s-all').addEventListener('click',()=>{$('s-district').value='';$('s-group').value='';loadDonors();});
$('donor-form').addEventListener('submit',e=>{e.preventDefault();
  submitForm('donor-form','/api/donors','donor-msg','✅ Register হয়ে গেছে! আপনার তথ্য এখন donor list আর Telegram-এ দেখা যাবে।',loadDonors);});
$('request-form').addEventListener('submit',e=>{e.preventDefault();
  submitForm('request-form','/api/requests','request-msg','✅ Request post হয়ে গেছে! Telegram-এ auto-post হয়েছে, donor-দের notification গেছে।',loadRequests);});
loadDonors();loadRequests();
setInterval(()=>{loadDonors();loadRequests();},60000);
</script>
</body>
</html>"""
    return (html.replace("__DISTRICTS__", district_opts)
                .replace("__GROUPS__", group_opts)
                .replace("__BOT__", BOT_URL)
                .replace("__TG_GROUP__", GROUP_URL)
                .replace("__TG_CHANNEL__", CHANNEL_URL)
                .replace("__FB_PAGE__", fb_page)
                .replace("__FB_GROUP__", fb_group))


def _make_api_handlers(app):
    """Tornado handlers (tornado ships with PTB[webhooks])."""
    import tornado.web

    class Base(tornado.web.RequestHandler):
        def set_default_headers(self):
            self.set_header("Access-Control-Allow-Origin", "*")
            self.set_header("Access-Control-Allow-Methods", "GET,POST,OPTIONS")
            self.set_header("Access-Control-Allow-Headers", "Content-Type")
            self.set_header("Content-Type", "application/json; charset=utf-8")

        def options(self, *a):
            self.set_status(204); self.finish()

        def send_json(self, status, obj):
            self.set_status(status)
            self.finish(json.dumps(obj, ensure_ascii=False))

        def params(self):
            return {k: v[0].decode() for k, v in
                    self.request.query_arguments.items()}

        def body_json(self):
            if len(self.request.body or b"") > 65536:
                return "too_large"
            try:
                return json.loads(self.request.body or b"{}")
            except (ValueError, UnicodeDecodeError):
                return None

        def limited(self, bucket, limit, window):
            if _rate_ok(self.request.remote_ip or "?", bucket, limit, window):
                return False
            self.send_json(429, {"ok": False,
                                 "error": "too many requests, try later"})
            return True

    class Donors(Base):
        def get(self):
            if self.limited("get", 120, 60):
                return
            self.send_json(200, api_list_donors(self.params()))

        async def post(self):
            if self.limited("donor_post", 5, 3600):
                return
            data = self.body_json()
            if data == "too_large":
                return self.send_json(413, {"ok": False, "error": "too large"})
            if data is None:
                return self.send_json(400, {"ok": False,
                                            "error": "invalid JSON"})
            status, obj = api_create_donor(data)
            uid = obj.pop("_uid", None)
            if status == 201 and uid is not None:
                await announce_donor(app.bot, uid)
            self.send_json(status, obj)

    class Requests(Base):
        def get(self):
            if self.limited("get", 120, 60):
                return
            self.send_json(200, api_list_requests(self.params()))

        async def post(self):
            if self.limited("request_post", 3, 3600):
                return
            data = self.body_json()
            if data == "too_large":
                return self.send_json(413, {"ok": False, "error": "too large"})
            if data is None:
                return self.send_json(400, {"ok": False,
                                            "error": "invalid JSON"})
            status, obj = api_create_request(data)
            if status == 201:
                await _notify_website_request(app, obj, data)
            obj.pop("_targets", None)
            self.send_json(status, obj)

    class Webhook(Base):
        async def post(self):
            # Only Telegram knows the secret set in set_webhook; without
            # it anyone could forge updates impersonating any user.
            if not secrets.compare_digest(
                    self.request.headers.get(
                        "X-Telegram-Bot-Api-Secret-Token", ""), WEBHOOK_SECRET):
                return self.send_json(403, {"ok": False})
            try:
                update = Update.de_json(
                    json.loads(self.request.body or b"{}"), app.bot)
            except (ValueError, UnicodeDecodeError):
                return self.send_json(400, {"ok": False})
            await app.update_queue.put(update)
            self.send_json(200, {"ok": True})

    class FbWebhook(Base):
        def get(self):
            # Meta subscription handshake: echo hub.challenge only
            # when hub.verify_token matches FB_WEBHOOK_VERIFY_TOKEN.
            params = self.params()
            if FB_WEBHOOK_VERIFY_TOKEN and \
                    params.get("hub.mode") == "subscribe" and \
                    secrets.compare_digest(
                        params.get("hub.verify_token", ""),
                        FB_WEBHOOK_VERIFY_TOKEN):
                self.set_header("Content-Type", "text/plain; charset=utf-8")
                self.finish(params.get("hub.challenge", ""))
            else:
                self.send_json(403, {"ok": False})

        async def post(self):
            body = self.request.body or b""
            if len(body) > 262144:
                return self.send_json(413, {"ok": False})
            if not fb_signature_ok(
                    body, self.request.headers.get(
                        "X-Hub-Signature-256", "")):
                return self.send_json(403, {"ok": False})
            try:
                payload = json.loads(body or b"{}")
            except (ValueError, UnicodeDecodeError):
                return self.send_json(400, {"ok": False})
            try:
                await process_fb_payload(app.bot, payload)
            except Exception as e:  # never make Meta retry-storm us
                print(f"fb webhook processing failed: {e}", flush=True)
            self.send_json(200, {"ok": True})

    class Website(Base):
        def get(self):
            self.set_header("Content-Type", "text/html; charset=utf-8")
            self.finish(website_html())

    class Health(Base):
        def get(self):
            self.send_json(200, {"ok": True, "service": "Blood Donor BD",
                                 "website": "/",
                                 "api": ["/api/donors", "/api/requests",
                                         "/fb-webhook"]})

    return [("/", Website), ("/health", Health),
            ("/api/donors", Donors), ("/api/requests", Requests),
            ("/webhook", Webhook), ("/fb-webhook", FbWebhook)]


async def _run_webhook_with_api(app, port, webhook_url):
    import tornado.web
    await app.initialize()          # runs post_init (commands + news job)
    await app.start()               # processes update_queue
    await app.bot.set_webhook(url=webhook_url.rstrip("/") + "/webhook",
                              secret_token=WEBHOOK_SECRET)
    server = tornado.web.Application(_make_api_handlers(app))
    server.listen(port, address="0.0.0.0")
    print(f"Startup: webhook+API listening port={port}", flush=True)
    try:
        await asyncio.Event().wait()
    finally:
        await app.stop()
        await app.shutdown()


async def post_init(app):
    if getattr(app, "job_queue", None):
        app.job_queue.run_repeating(
            refresh_news, interval=6 * 3600, first=60,
            name="blood-news-refresh")
    await app.bot.set_my_commands([
        BotCommand("start", "শুরু করো / Menu"),
        BotCommand("profile", "আমার Profile"),
        BotCommand("district", "জেলা বদলাও"),
        BotCommand("donor", "Donor হিসেবে Register"),
        BotCommand("request", "রক্ত দরকার (Request)"),
        BotCommand("posts", "সব জেলার পোস্ট"),
        BotCommand("donors", "কে কে রক্ত দিতে চায়"),
        BotCommand("division", "বিভাগ অনুযায়ী"),
        BotCommand("news", "রক্তদান News"),
        BotCommand("help", "সাহায্য / নিয়ম"),
    ])


def main():
    if not BOT_TOKEN:
        raise RuntimeError("BOT_TOKEN environment variable is missing or empty")
    init_db()
    app = Application.builder().token(BOT_TOKEN).post_init(post_init).build()
    app.add_handler(CommandHandler("start", start))
    for _cmd, _data in (("profile", "profile"), ("district", "change_district"),
                        ("donor", "donor"), ("request", "request"),
                        ("posts", "all_posts"), ("donors", "donors"),
                        ("division", "division"), ("news", "news"), ("help", "help")):
        app.add_handler(CommandHandler(_cmd, _command(_data)))
    app.add_handler(CallbackQueryHandler(on_button))
    # Group cross-post first: member blood posts in TG_GROUP_ID.
    # (Bot must be admin + privacy mode off to see ordinary messages.)
    app.add_handler(MessageHandler(
        filters.ChatType.GROUPS & (filters.TEXT | filters.CAPTION),
        on_group_message))
    app.add_handler(MessageHandler(filters.PHOTO, on_photo))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    port = os.environ.get("PORT", "").strip()
    webhook_url = os.environ.get("RENDER_EXTERNAL_URL", "").strip()
    if port and webhook_url:
        print(f"Startup: mode=webhook port={port}", flush=True)
        asyncio.run(_run_webhook_with_api(app, int(port), webhook_url))
    else:
        print(f"Startup: mode=polling port={port or 'none'}", flush=True)
        app.run_polling()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        print("Fatal startup/runtime error:", file=sys.stderr, flush=True)
        traceback.print_exc()
        raise
