"""Blood Donor BD Telegram bot (Bangla).

64 districts: each user selects their own district and only receives
blood-request notifications for that district. Donor registration,
donor search by district + blood group, and district-only blood
request broadcast. Token from BOT_TOKEN env only — never hard-code it.
"""
import os
import sqlite3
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
            availability TEXT, facebook TEXT)""")
        c.execute("""CREATE TABLE IF NOT EXISTS requests(
            id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER,
            district TEXT, blood_group TEXT, details TEXT, created TEXT,
            emergency INTEGER DEFAULT 0)""")
        # Migrate DBs created by older versions (missing columns broke
        # profile / invite / search / all-posts with KeyError).
        for table, cols in (
            ("users", {"last_donation": "TEXT", "referred_by": "INTEGER",
                       "referrals": "INTEGER DEFAULT 0",
                       "full_name": "TEXT", "gmail": "TEXT",
                       "whatsapp": "TEXT", "telegram_contact": "TEXT",
                       "address": "TEXT", "availability": "TEXT",
                       "facebook": "TEXT"}),
            ("requests", {"emergency": "INTEGER DEFAULT 0"}),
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


def donor_line(d, group=None):
    name = _col(d, "full_name") or d["name"]
    lines = [f"• {name} — {group or d['blood_group']}, {d['district']}"]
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
    _, note = eligibility(_col(d, "last_donation"))
    if note:
        lines.append(f"   {note}")
    return "\n".join(lines)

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
        [InlineKeyboardButton("ℹ️ সাহায্য / নিয়ম", callback_data="help")],
    ])


REPLY_LABELS = {
    "🩸 Donor Register": "donor", "🔎 Donor খুঁজো": "search",
    "🚨 রক্ত দরকার": "request", "👤 আমার Profile": "profile",
    "🌍 সব জেলার পোস্ট": "all_posts", "🩸 কে কে রক্ত দিতে চায়": "donors",
    "📍 জেলা বদলাও": "change_district", "👥 Invite": "invite",
    "ℹ️ সাহায্য": "help", "🏠 Menu": "menu",
}


def main_keyboard():
    labels = list(REPLY_LABELS)
    return ReplyKeyboardMarkup(
        [[KeyboardButton(labels[i]), KeyboardButton(labels[i + 1])]
         for i in range(0, len(labels), 2)],
        resize_keyboard=True, is_persistent=True)


async def reply_long(message, text, reply_markup=None):
    """Telegram rejects messages over 4096 chars; send in chunks."""
    chunks, cur = [], ""
    for line in text.split("\n"):
        line = line[:3500]
        if len(cur) + len(line) + 1 > 3500 and cur:
            chunks.append(cur); cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        chunks.append(cur)
    for i, chunk in enumerate(chunks):
        await message.reply_text(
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


async def show_home(message, user_id):
    row = get_user(user_id)
    if not row or not row["activated"]:
        await message.reply_text(
            "স্বাগতম! অ্যাকাউন্ট active করতে আগে এগুলোতে join করো, "
            "তারপর ✅ Join করেছি চাপ দাও।", reply_markup=gate_markup())
    elif not row["district"]:
        await message.reply_text(
            "তুমি কোন জেলায় থাকো? জেলা select করো — শুধু তোমার জেলার "
            "রক্তের খবরই তুমি পাবে, অন্য জেলার না।",
            reply_markup=district_markup("own"))
    else:
        donors, users, districts = stats()
        await message.reply_text(
            f"🩸 Blood Donor BD — সারা বাংলাদেশ\nতোমার জেলা: {row['district']}\n"
            "শুধু এই জেলার রক্তের request তুমি পাবে।\n\n"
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
    ("address", "📍 তুমি কোথায় থাকো? ঠিকানা / এলাকা লিখে পাঠাও (যেমন: গাইবান্ধা সদর, স্টেশন রোড)।"),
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
        if "facebook.com" not in value and "fb.com" not in value:
            if value.startswith("http") or " " in value or len(value) < 3:
                return False, None, "Facebook profile link দাও, অথবা Skip করো।"
            value = f"https://www.facebook.com/{value.lstrip('@')}"
        elif not value.startswith("http"):
            value = "https://" + value
        return True, value, ""
    if len(text) < 2:
        return False, None, "আরেকটু বিস্তারিত লিখে পাঠাও, অথবা Skip করো।"
    return True, text, ""


async def ask_reg_field(message, context, index):
    if index >= len(REG_FIELDS):
        context.user_data.pop("awaiting", None)
        await message.reply_text(
            "✅ Donor registration সম্পূর্ণ! তোমার জেলায় রক্ত দরকার হলে "
            "খবর পাবে। Profile থেকে সব তথ্য দেখতে পারো।",
            reply_markup=menu())
        return
    key, prompt = REG_FIELDS[index]
    context.user_data["awaiting"] = f"reg:{key}"
    intro = ""
    if index == 0:
        intro = ("আরও কিছু তথ্য দিলে রক্ত যার দরকার সে সহজে তোমার সাথে "
                 "যোগাযোগ করতে পারবে — এক ঠিকানায় না পেলে অন্য ঠিকানায়।\n"
                 "⚠️ যেসব তথ্য দেবে সেগুলো রক্ত খোঁজা মানুষেরা donor list-এ "
                 "দেখতে পাবে। প্রতিটাই optional, চাইলে Skip করতে পারো।\n\n")
    await message.reply_text(
        intro + prompt + f"\n({index + 1}/{len(REG_FIELDS)})",
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("⏭️ Skip", callback_data=f"reg_skip:{key}")]]))


async def on_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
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
    if awaiting == "phone":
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
        if value:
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
            await update.message.reply_text(
                err, reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏭️ Skip",
                                         callback_data=f"reg_skip:{key}")]]))
            return
        with db() as c:
            c.execute(f"UPDATE users SET {key}=? WHERE user_id=?",
                      (value, user.id))
        await ask_reg_field(update.message, context, REG_KEYS.index(key) + 1)
    elif awaiting == "request_details":
        context.user_data.pop("awaiting", None)
        district = context.user_data.pop("request_district", None)
        group = context.user_data.pop("request_group", None)
        emergency = context.user_data.pop("request_emergency", 0)
        if not district or not group:
            await show_home(update.message, user.id)
            return
        with db() as c:
            c.execute(
                "INSERT INTO requests(user_id, district, blood_group, "
                "details, created, emergency) VALUES(?,?,?,?,?,?)",
                (user.id, district, group, text,
                 datetime.now(timezone.utc).isoformat(), emergency))
            # Broadcast ONLY to users of that district.
            targets = c.execute(
                "SELECT user_id FROM users WHERE district=? AND "
                "activated=1 AND user_id!=?", (district, user.id)).fetchall()
        contact = f"@{user.username}" if user.username else user.first_name
        sent = 0
        for t in targets:
            try:
                await context.bot.send_message(
                    t["user_id"],
                    f"{'🚨 জরুরি! ' if emergency else ''}রক্ত দরকার!\n"
                    f"জেলা: {district}\nBlood group: {group}\nবিবরণ: {text}\n"
                    f"যোগাযোগ: {contact}\n"
                    f"⏰ {REQUEST_EXPIRY_HOURS} ঘণ্টার মধ্যে যোগাযোগ করো, "
                    "এরপর request-এর মেয়াদ শেষ।\n"
                    "⚠️ টাকা লেনদেন করো না, হাসপাতালে যাচাই করে রক্ত দাও।")
                sent += 1
            except Exception:
                pass
        await update.message.reply_text(
            f"✅ Request পাঠানো হয়েছে {district} জেলার {sent} জনকে। "
            "অন্য জেলার কেউ এই খবর পায়নি।\n"
            f"⏰ {REQUEST_EXPIRY_HOURS} ঘণ্টা পর এই request-এর মেয়াদ শেষ হবে।",
            reply_markup=menu())
    else:
        await show_home(update.message, user.id)


async def on_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if q.message is None:
        return
    user = q.from_user
    row = ensure_user(user)
    data = q.data

    if data == "noop":
        return
    if data == "activate":
        with db() as c:
            c.execute("UPDATE users SET activated=1 WHERE user_id=?",
                      (user.id,))
        await q.message.reply_text("🎉 তোমার অ্যাকাউন্ট active হয়ে গেছে!")
        await show_home(q.message, user.id)
        return
    if not row["activated"]:
        await show_home(q.message, user.id)
        return

    if data == "menu":
        await show_home(q.message, user.id)

    elif data.startswith("dpage:"):
        parts = data.split(":")
        if len(parts) != 3 or not parts[2].lstrip("-").isdigit():
            await show_home(q.message, user.id); return
        _, mode, page = parts
        await q.message.reply_text("জেলা select করো:",
                                   reply_markup=district_markup(mode, int(page)))

    elif data.startswith("dpick:"):
        parts = data.split(":")
        if len(parts) != 3 or not parts[2].isdigit() or int(parts[2]) >= len(DISTRICTS):
            await show_home(q.message, user.id); return
        _, mode, idx = parts
        district = DISTRICTS[int(idx)]
        if mode in ("own", "change"):
            with db() as c:
                c.execute("UPDATE users SET district=? WHERE user_id=?",
                          (district, user.id))
            await q.message.reply_text(
                f"✅ তোমার জেলা: {district}\nএখন থেকে শুধু {district} "
                "জেলার রক্তের খবর পাবে।", reply_markup=menu())
        elif mode == "search":
            context.user_data["search_district"] = district
            await q.message.reply_text(
                f"{district} জেলায় কোন blood group খুঁজছো?",
                reply_markup=group_markup("sgroup"))
        elif mode == "request":
            context.user_data["request_district"] = district
            await q.message.reply_text(
                f"{district} জেলায় কোন blood group দরকার?",
                reply_markup=group_markup("rgroup"))
        else:
            await show_home(q.message, user.id)

    elif data == "change_district":
        await q.message.reply_text(
            "নতুন জেলা select করো:",
            reply_markup=district_markup("change"))

    elif data == "donor":
        if not row["district"]:
            await show_home(q.message, user.id)
            return
        await q.message.reply_text("তোমার blood group কোনটি?",
                                   reply_markup=group_markup("dgroup"))

    elif data.startswith("dgroup:"):
        _i = data.split(":")[1]
        if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
            await show_home(q.message, user.id); return
        group = BLOOD_GROUPS[int(_i)]
        with db() as c:
            c.execute("UPDATE users SET blood_group=?, is_donor=1 "
                      "WHERE user_id=?", (group, user.id))
        context.user_data["awaiting"] = "phone"
        await q.message.reply_text(
            f"Blood group: {group} ✅\nতোমার mobile number লিখে পাঠাও "
            "(donor খুঁজলে মানুষ যোগাযোগ করতে পারবে), অথবা Skip করো।",
            reply_markup=InlineKeyboardMarkup([[
                InlineKeyboardButton("⏭️ Skip", callback_data="phone_skip")]]))

    elif data == "phone_skip":
        context.user_data.pop("awaiting", None)
        await ask_last_donation(q.message, context)

    elif data == "donation_skip":
        context.user_data.pop("awaiting", None)
        await ask_reg_field(q.message, context, 0)

    elif data.startswith("reg_skip:"):
        key = data.split(":", 1)[1]
        if key not in REG_KEYS:
            await show_home(q.message, user.id); return
        await ask_reg_field(q.message, context, REG_KEYS.index(key) + 1)

    elif data == "search":
        await q.message.reply_text(
            "কোন জেলায় donor খুঁজছো?",
            reply_markup=district_markup("search"))

    elif data.startswith("sgroup:"):
        _i = data.split(":")[1]
        if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
            await show_home(q.message, user.id); return
        group = BLOOD_GROUPS[int(_i)]
        district = context.user_data.pop("search_district", row["district"])
        with db() as c:
            donors = c.execute(
                "SELECT * FROM users WHERE district=? "
                "AND blood_group=? AND is_donor=1 LIMIT 20",
                (district, group)).fetchall()
        if not donors:
            text = (f"{district} জেলায় {group} donor এখনো register করেনি। "
                    "🚨 রক্ত দরকার button দিয়ে request পাঠাতে পারো।")
        else:
            lines = [f"🩸 {district} — {group} donor ({len(donors)} জন):"]
            lines += [donor_line(d, group) for d in donors]
            text = "\n".join(lines)
        await reply_long(q.message, text, reply_markup=menu())

    elif data == "request":
        if not row["district"]:
            await show_home(q.message, user.id)
            return
        await q.message.reply_text(
            "কোন জেলায় রক্ত দরকার?",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton(f"📍 আমার জেলা ({row['district']})",
                                      callback_data="request_own")],
                [InlineKeyboardButton("🗺️ অন্য জেলা",
                                      callback_data="request_other")],
            ]))

    elif data == "request_own":
        if not row["district"]:
            await show_home(q.message, user.id); return
        context.user_data["request_district"] = row["district"]
        await q.message.reply_text("কোন blood group দরকার?",
                                   reply_markup=group_markup("rgroup"))

    elif data == "request_other":
        await q.message.reply_text(
            "জেলা select করো:", reply_markup=district_markup("request"))

    elif data.startswith("rgroup:"):
        _i = data.split(":")[1]
        if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
            await show_home(q.message, user.id); return
        context.user_data["request_group"] = BLOOD_GROUPS[int(_i)]
        await q.message.reply_text(
            "এটা কি জরুরি (আজই লাগবে)?",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🚨 হ্যাঁ, জরুরি", callback_data="emg:1")],
                [InlineKeyboardButton("সাধারণ request", callback_data="emg:0")],
            ]))

    elif data.startswith("emg:"):
        if not context.user_data.get("request_district") or not context.user_data.get("request_group"):
            await show_home(q.message, user.id); return
        context.user_data["request_emergency"] = 1 if data.split(":")[1] == "1" else 0
        context.user_data["awaiting"] = "request_details"
        await q.message.reply_text(
            "হাসপাতালের নাম, কখন লাগবে, যোগাযোগের number — সব লিখে পাঠাও।\n"
            f"নোট: এই request {REQUEST_EXPIRY_HOURS} ঘণ্টা পর মেয়াদ শেষ ধরা হবে।")

    elif data == "all_posts":
        with db() as c:
            posts = c.execute(
                "SELECT district, blood_group, details, created, emergency "
                "FROM requests WHERE created >= ? "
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
                    f"\n{'🚨 জরুরি ' if p['emergency'] else ''}{p['district']} — {p['blood_group']}\n"
                    f"{p['details']}\n🕐 {when}")
            text = "\n".join(lines)
        await reply_long(q.message, text, reply_markup=menu())

    elif data == "donors":
        rows = [[InlineKeyboardButton("সব group", callback_data="donors_all")]]
        for i in range(0, len(BLOOD_GROUPS), 4):
            rows.append([InlineKeyboardButton(
                g, callback_data=f"donors_group:{i + j}")
                for j, g in enumerate(BLOOD_GROUPS[i:i + 4])])
        await q.message.reply_text(
            "🩸 কে কে রক্ত দিতে চায় — কোন blood group দেখবে?",
            reply_markup=InlineKeyboardMarkup(rows))

    elif data == "donors_all" or data.startswith("donors_group:"):
        if data == "donors_all":
            group = None
        else:
            _i = data.split(":")[1]
            if not _i.isdigit() or int(_i) >= len(BLOOD_GROUPS):
                await show_home(q.message, user.id); return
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
        await reply_long(q.message, text, reply_markup=menu())

    elif data == "invite":
        me = await context.bot.get_me()
        count = row["referrals"] or 0
        await q.message.reply_text(
            f"👥 তোমার invite link:\nhttps://t.me/{me.username}?start=ref_{user.id}\n\n"
            f"এই link দিয়ে এখন পর্যন্ত {count} জন join করেছে।\n"
            "বন্ধুদের পাঠাও — যত donor বাড়বে, তত প্রাণ বাঁচবে।",
            reply_markup=menu())

    elif data == "help":
        await q.message.reply_text(
            "ℹ️ সাহায্য / নিয়ম\n\n"
            "1️⃣ নিজের জেলা select করো — শুধু নিজের জেলার রক্তের খবর পাবে।\n"
            "2️⃣ Donor register করলে তোমার blood group ও জেলা list-এ থাকবে।\n"
            "3️⃣ রক্ত দরকার হলে Request পাঠাও — ওই জেলার সবাই খবর পাবে।\n"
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
        await q.message.reply_text(
            f"👤 {_col(row, 'full_name') or row['name']}\n"
            f"📍 জেলা: {row['district'] or 'select করা হয়নি'}\n"
            f"🩸 Blood group: {row['blood_group'] or 'দেওয়া হয়নি'}\n"
            f"Donor: {'হ্যাঁ ✅' if row['is_donor'] else 'না'}\n"
            f"📱 Phone: {_v('phone')}\n"
            f"💬 WhatsApp: {_v('whatsapp')}"
            + (f" ({wa_link})" if wa_link else "") + "\n"
            f"✈️ Telegram: {_v('telegram_contact')}\n"
            f"✉️ Gmail: {_v('gmail')}\n"
            f"📘 Facebook: {_v('facebook')}\n"
            f"🏠 ঠিকানা/এলাকা: {_v('address')}\n"
            f"🕐 কবে free: {_v('availability')}\n"
            f"🗓️ শেষ রক্তদান: {(row['last_donation'] or 'দেওয়া হয়নি')[:10]}\n"
            f"{eligibility(row['last_donation'])[1]}\n"
            f"👥 Invite করেছে: {row['referrals'] or 0} জন",
            reply_markup=menu())
    else:
        await show_home(q.message, user.id)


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


async def post_init(app):
    await app.bot.set_my_commands([
        BotCommand("start", "শুরু করো / Menu"),
        BotCommand("profile", "আমার Profile"),
        BotCommand("district", "জেলা বদলাও"),
        BotCommand("donor", "Donor হিসেবে Register"),
        BotCommand("request", "রক্ত দরকার (Request)"),
        BotCommand("posts", "সব জেলার পোস্ট"),
        BotCommand("donors", "কে কে রক্ত দিতে চায়"),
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
                        ("help", "help")):
        app.add_handler(CommandHandler(_cmd, _command(_data)))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    port = os.environ.get("PORT", "").strip()
    webhook_url = os.environ.get("RENDER_EXTERNAL_URL", "").strip()
    if port and webhook_url:
        print(f"Startup: mode=webhook port={port}", flush=True)
        app.run_webhook(listen="0.0.0.0", port=int(port), url_path="webhook",
                        webhook_url=webhook_url.rstrip("/") + "/webhook")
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
