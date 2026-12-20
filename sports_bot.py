"""
Sports Predictions Telegram Bot
Football (PL, La Liga, Serie A, Bundesliga, Ligue 1, UCL) + NBA
Stats model (Poisson / Elo) -> numbers. Claude -> plain-language reasoning (optional).
"""
import asyncio
import html
import logging
import math
import os
import sqlite3
import sys
import time
from collections import defaultdict
from datetime import datetime, time as dtime, timedelta, timezone
from zoneinfo import ZoneInfo

import httpx
from dotenv import load_dotenv
from telegram import InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.constants import ParseMode
from telegram.error import BadRequest
from telegram.ext import Application, CallbackQueryHandler, CommandHandler, ContextTypes

load_dotenv()

# ───────────────────────── CONFIG ─────────────────────────
TELEGRAM_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
FOOTBALL_DATA_KEY = os.getenv("FOOTBALL_DATA_KEY", "")
ANTHROPIC_API_KEY = os.getenv("ANTHROPIC_API_KEY", "")  # optional
CLAUDE_MODEL = os.getenv("CLAUDE_MODEL", "claude-haiku-5-5")
DAILY_HOUR = int(os.getenv("DAILY_HOUR", "8"))  # Lagos time
DB_PATH = os.getenv("DB_PATH", "sportsbot.db")
DATABASE_URL = os.getenv("DATABASE_URL", "")  # Postgres URL (use on Render)
SECRET = os.getenv("SECRET", "")  # protects the webhook and cron links
TZ = ZoneInfo("Africa/Lagos")

LEAGUES = {
    "PL": "🏴 Premier League",
    "PD": "🇪🇸 La Liga",
    "SA": "🇮🇹 Serie A",
    "BL1": "🇩🇪 Bundesliga",
    "FL1": "🇫🇷 Ligue 1",
    "CL": "🏆 Champions League",
}
DISCLAIMER = "⚠️ Estimates, not guarantees. No tip wins every time. Bet responsibly (18+)."

logging.basicConfig(format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO)
log = logging.getLogger("sportsbot")


# ───────────────────────── STORAGE ─────────────────────────
# Postgres if DATABASE_URL is set (needed on Render free, whose disk is wiped on restart).
# Otherwise a local SQLite file (fine for testing on your phone/PC).
PG = DATABASE_URL.startswith("postgres")


def run(sql, params=(), fetch=None):
    if PG:
        import psycopg
        with psycopg.connect(DATABASE_URL, connect_timeout=10) as con:
            cur = con.execute(sql.replace("?", "%s"), params)
            return cur.fetchall() if fetch == "all" else cur.fetchone() if fetch == "one" else None
    con = sqlite3.connect(DB_PATH)
    try:
        cur = con.execute(sql, params)
        out = cur.fetchall() if fetch == "all" else cur.fetchone() if fetch == "one" else None
        con.commit()
        return out
    finally:
        con.close()


def run_many(sql, rows):
    if not rows:
        return
    if PG:
        import psycopg
        with psycopg.connect(DATABASE_URL, connect_timeout=10) as con:
            con.cursor().executemany(sql.replace("?", "%s"), rows)
        return
    con = sqlite3.connect(DB_PATH)
    try:
        con.executemany(sql, rows)
        con.commit()
    finally:
        con.close()


def init_db():
    run("CREATE TABLE IF NOT EXISTS subs (chat_id BIGINT PRIMARY KEY)")
    run("CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT)")
    run("""CREATE TABLE IF NOT EXISTS preds (
            key TEXT PRIMARY KEY, sport TEXT, league TEXT, match TEXT,
            kickoff TEXT, pick TEXT, prob REAL, created TEXT)""")
    for col, typ in (("home", "TEXT"), ("away", "TEXT"), ("outcome", "TEXT"), ("correct", "INTEGER")):
        try:
            run(f"ALTER TABLE preds ADD COLUMN {col} {typ}")
        except Exception:
            pass  # column already exists


def sub_add(chat_id):
    run("INSERT INTO subs (chat_id) VALUES (?) ON CONFLICT DO NOTHING", (chat_id,))


def sub_remove(chat_id):
    run("DELETE FROM subs WHERE chat_id=?", (chat_id,))


def sub_all():
    return [r[0] for r in run("SELECT chat_id FROM subs", fetch="all")]


def meta_get(k):
    row = run("SELECT v FROM meta WHERE k=?", (k,), "one")
    return row[0] if row else None


def meta_set(k, v):
    run("INSERT INTO meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v", (k, v))


def log_preds(preds):
    now = datetime.now(timezone.utc).isoformat()
    run_many(
        "INSERT INTO preds (key,sport,league,match,kickoff,pick,prob,created,home,away) "
        "VALUES (?,?,?,?,?,?,?,?,?,?) ON CONFLICT DO NOTHING",
        [(p["key"], p["sport"], p["league"], f'{p["home"]} vs {p["away"]}', p["utc"].isoformat(),
          p["pick"], p["pick_p"], now, p["home"], p["away"]) for p in preds],
    )


# ───────────────────────── MODELS ─────────────────────────
def _pois(k, lam):
    return math.exp(-lam) * lam**k / math.factorial(k)


def fit_football(matches, half_life=120.0, prior=4.0):
    """Attack/defence strengths from goals, recent games weigh more, shrunk toward average."""
    now = datetime.now(timezone.utc)
    gf, ga, w = defaultdict(float), defaultdict(float), defaultdict(float)
    hg = ag = tw = 0.0
    for m in matches:
        age = max((now - m["utc"]).total_seconds() / 86400, 0)
        wt = 0.5 ** (age / half_life)
        h, a = m["home"], m["away"]
        gf[h] += wt * m["hg"]; ga[h] += wt * m["ag"]; w[h] += wt
        gf[a] += wt * m["ag"]; ga[a] += wt * m["hg"]; w[a] += wt
        hg += wt * m["hg"]; ag += wt * m["ag"]; tw += wt
    if tw < 5:
        return None
    home_avg, away_avg = hg / tw, ag / tw
    avg = (home_avg + away_avg) / 2
    att = {t: (gf[t] + prior * avg) / ((w[t] + prior) * avg) for t in w}
    dfn = {t: (ga[t] + prior * avg) / ((w[t] + prior) * avg) for t in w}
    return {"att": att, "dfn": dfn, "home": home_avg, "away": away_avg}


def predict_football(fit, home, away):
    lh = fit["home"] * fit["att"].get(home, 1.0) * fit["dfn"].get(away, 1.0)
    la = fit["away"] * fit["att"].get(away, 1.0) * fit["dfn"].get(home, 1.0)
    ph = pd = pa = over = btts = 0.0
    scores = []
    for i in range(11):
        for j in range(11):
            p = _pois(i, lh) * _pois(j, la)
            scores.append((p, i, j))
            if i > j: ph += p
            elif i == j: pd += p
            else: pa += p
            if i + j > 2: over += p
            if i > 0 and j > 0: btts += p
    tot = ph + pd + pa
    scores.sort(reverse=True)
    return {
        "p_home": ph / tot, "p_draw": pd / tot, "p_away": pa / tot,
        "xg_h": lh, "xg_a": la, "over25": over / tot, "btts": btts / tot,
        "scores": [(f"{i}-{j}", p / tot) for p, i, j in scores[:3]],
    }


def form_string(matches, team, n=5):
    mine = sorted([m for m in matches if team in (m["home"], m["away"])], key=lambda m: m["utc"])[-n:]
    out = ""
    for m in mine:
        gf, ga = (m["hg"], m["ag"]) if m["home"] == team else (m["ag"], m["hg"])
        out += "W" if gf > ga else "D" if gf == ga else "L"
    return out or "n/a"


def build_elo(games, k=20.0, hfa=100.0):
    r = defaultdict(lambda: 1500.0)
    pf, pa, n = defaultdict(float), defaultdict(float), defaultdict(int)
    for g in sorted(games, key=lambda g: g["utc"]):
        h, a = g["home"], g["away"]
        diff = r[h] + hfa - r[a]
        exp_h = 1 / (1 + 10 ** (-diff / 400))
        mov = g["hs"] - g["as"]
        if mov == 0:
            continue
        res = 1.0 if mov > 0 else 0.0
        win_diff = diff if mov > 0 else -diff
        mult = ((abs(mov) + 3) ** 0.8) / (7.5 + 0.006 * win_diff)
        delta = k * mult * (res - exp_h)
        r[h] += delta; r[a] -= delta
        pf[h] += g["hs"]; pa[h] += g["as"]; n[h] += 1
        pf[a] += g["as"]; pa[a] += g["hs"]; n[a] += 1
    return {"r": r, "pf": pf, "pa": pa, "n": n, "hfa": hfa}


def predict_nba(elo, home, away):
    r, hfa = elo["r"], elo["hfa"]
    diff = r[home] + hfa - r[away]
    p_home = 1 / (1 + 10 ** (-diff / 400))

    def ppg(t, d):
        return d[t] / elo["n"][t] if elo["n"][t] else 112.0

    total = (ppg(home, elo["pf"]) + ppg(away, elo["pa"]) + ppg(away, elo["pf"]) + ppg(home, elo["pa"])) / 2
    return {"p_home": p_home, "p_away": 1 - p_home, "margin": diff / 28.0, "total": total,
            "elo_h": r[home], "elo_a": r[away]}


# ───────────────────────── DATA PROVIDERS ─────────────────────────
_cache = {}
_fd_lock = asyncio.Lock()
_fd_last = 0.0


async def cached(key, ttl, fn):
    hit = _cache.get(key)
    if hit and time.time() - hit[0] < ttl:
        return hit[1]
    val = await fn()
    _cache[key] = (time.time(), val)
    return val


async def fd_get(path, params=None):
    """football-data.org free tier = 10 req/min, so we space calls out."""
    global _fd_last
    async with _fd_lock:
        wait = 6.5 - (time.monotonic() - _fd_last)
        if wait > 0:
            await asyncio.sleep(wait)
        async with httpx.AsyncClient(timeout=25) as c:
            r = await c.get("https://api.football-data.org/v4" + path, params=params,
                            headers={"X-Auth-Token": FOOTBALL_DATA_KEY})
        _fd_last = time.monotonic()
    r.raise_for_status()
    return r.json()


def _parse_utc(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


def _team(t):
    return t.get("shortName") or t.get("name") or "?"


async def football_data(code):
    async def load():
        fin = await fd_get(f"/competitions/{code}/matches", {"status": "FINISHED"})
        today = datetime.now(timezone.utc).date()
        up = await fd_get(f"/competitions/{code}/matches", {
            "status": "SCHEDULED,TIMED", "dateFrom": today.isoformat(),
            "dateTo": (today + timedelta(days=7)).isoformat()})
        finished = []
        for m in fin.get("matches", []):
            ft = m["score"]["fullTime"]
            if ft["home"] is None or ft["away"] is None:
                continue
            finished.append({"home": _team(m["homeTeam"]), "away": _team(m["awayTeam"]),
                             "hg": ft["home"], "ag": ft["away"], "utc": _parse_utc(m["utcDate"])})
        upcoming = [{"id": str(m["id"]), "home": _team(m["homeTeam"]), "away": _team(m["awayTeam"]),
                     "utc": _parse_utc(m["utcDate"])} for m in up.get("matches", [])]
        upcoming.sort(key=lambda m: m["utc"])
        return finished, upcoming

    return await cached(f"fb:{code}", 30 * 60, load)


_nba_days = {}  # finished past days, kept in memory so we only ask ESPN once per day
ESPN_URL = "https://site.api.espn.com/apis/site/v2/sports/basketball/nba/scoreboard"


async def nba_data():
    async def load():
        now = datetime.now(timezone.utc)
        season_year = now.year if now.month >= 10 else now.year - 1
        today = now.date()
        days, d = [], datetime(season_year, 10, 1).date()
        while d <= today + timedelta(days=3):
            days.append(d)
            d += timedelta(days=1)
        sem = asyncio.Semaphore(6)

        async with httpx.AsyncClient(timeout=30) as c:
            async def get_day(day):
                key = day.strftime("%Y%m%d")
                if key in _nba_days:
                    return _nba_days[key]
                async with sem:
                    r = await c.get(ESPN_URL, params={"dates": key})
                r.raise_for_status()
                events = r.json().get("events", [])
                if day < today - timedelta(days=1):
                    _nba_days[key] = events
                return events

            results = await asyncio.gather(*[get_day(x) for x in days], return_exceptions=True)

        failed = [x for x in results if isinstance(x, Exception)]
        if len(failed) == len(results):
            raise failed[0]
        if failed:
            log.warning("NBA: %s of %s days failed to load", len(failed), len(results))

        finished, upcoming, seen = [], [], set()
        for res in results:
            if isinstance(res, Exception):
                continue
            for ev in res:
                if ev["id"] in seen:
                    continue
                seen.add(ev["id"])
                comp = ev["competitions"][0]
                teams = {t["homeAway"]: t for t in comp["competitors"]}
                if "home" not in teams or "away" not in teams:
                    continue
                h, a = teams["home"]["team"]["displayName"], teams["away"]["team"]["displayName"]
                utc = _parse_utc(ev["date"])
                if comp["status"]["type"]["completed"]:
                    finished.append({"home": h, "away": a, "utc": utc,
                                     "hs": int(float(teams["home"]["score"])),
                                     "as": int(float(teams["away"]["score"]))})
                elif utc > now:
                    upcoming.append({"id": ev["id"], "home": h, "away": a, "utc": utc})
        upcoming.sort(key=lambda m: m["utc"])
        return finished, upcoming

    return await cached("nba", 30 * 60, load)


# ───────────────────────── PREDICTION SERVICE ─────────────────────────
def _label(p):
    return "High" if p >= 0.55 else "Medium" if p >= 0.45 else "Low"


async def football_pred(code, match_id):
    finished, upcoming = await football_data(code)
    m = next((x for x in upcoming if x["id"] == match_id), None)
    fit = fit_football(finished)
    if not m or not fit:
        return None
    p = predict_football(fit, m["home"], m["away"])
    opts = [(f'{m["home"]} win', p["p_home"]), ("Draw", p["p_draw"]), (f'{m["away"]} win', p["p_away"])]
    pick, pick_p = max(opts, key=lambda o: o[1])
    p.update({
        "sport": "football", "league": LEAGUES[code], "key": f"fb:{code}:{match_id}",
        "home": m["home"], "away": m["away"], "utc": m["utc"], "pick": pick, "pick_p": pick_p,
        "form_h": form_string(finished, m["home"]), "form_a": form_string(finished, m["away"]),
    })
    return p


async def nba_pred(game_id):
    finished, upcoming = await nba_data()
    g = next((x for x in upcoming if x["id"] == game_id), None)
    if not g or len(finished) < 20:
        return None
    elo = build_elo(finished)
    p = predict_nba(elo, g["home"], g["away"])
    pick, pick_p = ((g["home"], p["p_home"]) if p["p_home"] >= 0.5 else (g["away"], p["p_away"]))
    p.update({"sport": "nba", "league": "🏀 NBA", "key": f"nba:{game_id}", "home": g["home"],
              "away": g["away"], "utc": g["utc"], "pick": f"{pick} win", "pick_p": pick_p})
    return p


async def top_picks(n=5, hours=36):
    limit = datetime.now(timezone.utc) + timedelta(hours=hours)
    now = datetime.now(timezone.utc)
    picks = []
    for code in LEAGUES:
        try:
            _, up = await football_data(code)
        except Exception as e:
            log.warning("league %s failed: %s", code, e)
            continue
        for m in up:
            if now < m["utc"] <= limit:
                p = await football_pred(code, m["id"])
                if p:
                    picks.append(p)
    try:
        _, up = await nba_data()
        for g in up:
            if now < g["utc"] <= limit:
                p = await nba_pred(g["id"])
                if p:
                    picks.append(p)
    except Exception as e:
        log.warning("nba failed: %s", e)
    picks.sort(key=lambda p: p["pick_p"], reverse=True)
    return picks[:n]


# ───────────────────────── AI EXPLANATION (optional) ─────────────────────────
_explain_cache = {}


def _fallback(p):
    if p["sport"] == "football":
        return (f'Model expects about {p["xg_h"]:.1f} goals for {p["home"]} and {p["xg_a"]:.1f} for '
                f'{p["away"]}. Recent form: {p["home"]} {p["form_h"]}, {p["away"]} {p["form_a"]}.')
    return (f'Rating gap favours {p["pick"].replace(" win", "")}, with an expected margin of '
            f'{abs(p["margin"]):.1f} points and about {p["total"]:.0f} total points.')


async def explain(p):
    if p["key"] in _explain_cache:
        return _explain_cache[p["key"]]
    text = _fallback(p)
    if ANTHROPIC_API_KEY:
        try:
            from anthropic import AsyncAnthropic
            facts = {k: (round(v, 3) if isinstance(v, float) else v) for k, v in p.items()
                     if k not in ("utc", "key")}
            resp = await AsyncAnthropic(api_key=ANTHROPIC_API_KEY).messages.create(
                model=CLAUDE_MODEL, max_tokens=220,
                system=("You explain sports predictions to everyday Nigerian fans in simple, friendly "
                        "English. Use ONLY the numbers given. Max 3 short sentences, under 60 words. "
                        "Never promise a win or say 'sure bet'."),
                messages=[{"role": "user", "content": f"Explain why the model likes this pick:\n{facts}"}],
            )
            text = resp.content[0].text.strip()
        except Exception as e:
            log.warning("AI explain failed: %s", e)
    _explain_cache[p["key"]] = text
    return text


# ───────────────────────── FORMATTING ─────────────────────────
def when(utc):
    return utc.astimezone(TZ).strftime("%a %d %b, %H:%M")


def e(s):
    return html.escape(str(s))


def pct(x):
    return f"{x * 100:.0f}%"


async def card(p):
    why = await explain(p)
    head = f'{"⚽" if p["sport"] == "football" else "🏀"} <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
    head += f'{e(p["league"])} · {when(p["utc"])} (WAT)\n\n'
    if p["sport"] == "football":
        body = (
            f'📊 <b>Win chances</b>\n{e(p["home"])} {pct(p["p_home"])} | Draw {pct(p["p_draw"])} | '
            f'{e(p["away"])} {pct(p["p_away"])}\n'
            f'⚽ Expected goals: {p["xg_h"]:.1f} – {p["xg_a"]:.1f}\n'
            f'🎯 Over 2.5: {pct(p["over25"])} · Both score: {pct(p["btts"])}\n'
            f'🔢 Likely scores: ' + ", ".join(f"{s} ({pct(pr)})" for s, pr in p["scores"]) + "\n"
            f'📈 Form: {e(p["home"])} {p["form_h"]} | {e(p["away"])} {p["form_a"]}\n'
        )
    else:
        body = (
            f'📊 <b>Win chances</b>\n{e(p["home"])} {pct(p["p_home"])} | {e(p["away"])} {pct(p["p_away"])}\n'
            f'📏 Expected margin: {abs(p["margin"]):.1f} pts for '
            f'{e(p["home"] if p["margin"] >= 0 else p["away"])}\n'
            f'🎯 Expected total points: {p["total"]:.0f}\n'
        )
    pick = f'\n✅ <b>Pick: {e(p["pick"])}</b> ({pct(p["pick_p"])} · {_label(p["pick_p"])} confidence)\n'
    return head + body + pick + f'\n🧠 {e(why)}\n\n{DISCLAIMER}'


# ───────────────────────── BOT UI ─────────────────────────
def main_menu():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("⚽ Football", callback_data="sp:fb"),
         InlineKeyboardButton("🏀 NBA", callback_data="sp:nba")],
        [InlineKeyboardButton("🔥 Top picks (next 36h)", callback_data="top")],
        [InlineKeyboardButton("📈 Track record", callback_data="rec")],
        [InlineKeyboardButton("🔔 Daily tips", callback_data="sub"),
         InlineKeyboardButton("ℹ️ How it works", callback_data="how")],
    ])


def back_row(target="menu"):
    return [InlineKeyboardButton("⬅️ Back", callback_data=target)]


WELCOME = ("👋 <b>Welcome to the Sports Predictions Bot</b>\n\n"
           "Pick a sport and I'll show you win chances, expected goals/points and a plain-English reason.\n\n"
           + DISCLAIMER)

HOW = ("ℹ️ <b>How it works</b>\n\n"
       "⚽ Football: a Poisson goals model built from this season's results (recent games count more).\n"
       "🏀 NBA: an Elo rating model that updates after every game.\n"
       "🧠 AI turns the numbers into a short explanation.\n\n"
       "I log every pick so accuracy can be tracked. " + DISCLAIMER)


async def safe_edit(q, text, markup=None):
    try:
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=markup,
                                  disable_web_page_preview=True)
    except BadRequest as ex:
        if "not modified" not in str(ex).lower():
            raise


async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(WELCOME, parse_mode=ParseMode.HTML, reply_markup=main_menu())


async def cmd_today(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = await update.message.reply_text("⏳ Crunching today's numbers…")
    await msg.edit_text(await picks_text(), parse_mode=ParseMode.HTML)


async def cmd_sub(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await asyncio.to_thread(sub_add, update.effective_chat.id)
    await update.message.reply_text(f"🔔 Subscribed! Top picks arrive daily at {DAILY_HOUR}:00 (Lagos time). /unsubscribe to stop.")


async def cmd_unsub(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await asyncio.to_thread(sub_remove, update.effective_chat.id)
    await update.message.reply_text("🔕 Unsubscribed.")


async def picks_text():
    picks = await top_picks()
    if not picks:
        return "No matches found in the next 36 hours (or data is still loading). Try again shortly."
    lines = ["🔥 <b>Top picks (next 36h)</b>\n"]
    for p in picks:
        lines.append(f'{"⚽" if p["sport"] == "football" else "🏀"} <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
                     f'   {when(p["utc"])} · ✅ {e(p["pick"])} ({pct(p["pick_p"])})')
    await asyncio.to_thread(log_preds, picks)
    return "\n".join(lines) + f"\n\n{DISCLAIMER}"


async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    d = q.data
    try:
        if d == "menu":
            await safe_edit(q, WELCOME, main_menu())
        elif d == "how":
            await safe_edit(q, HOW, InlineKeyboardMarkup([back_row()]))
        elif d == "sub":
            await asyncio.to_thread(sub_add, q.message.chat_id)
            await safe_edit(q, f"🔔 Subscribed! Daily picks at {DAILY_HOUR}:00 Lagos time.\n/unsubscribe to stop.",
                            InlineKeyboardMarkup([back_row()]))
        elif d == "rec":
            await safe_edit(q, await asyncio.to_thread(record_text), InlineKeyboardMarkup([back_row()]))
        elif d == "top":
            await safe_edit(q, "⏳ Crunching the numbers…")
            await safe_edit(q, await picks_text(), InlineKeyboardMarkup([back_row()]))
        elif d == "sp:fb":
            rows = [[InlineKeyboardButton(n, callback_data=f"lg:{c}")] for c, n in LEAGUES.items()]
            await safe_edit(q, "Pick a league:", InlineKeyboardMarkup(rows + [back_row()]))
        elif d.startswith("lg:"):
            code = d[3:]
            _, up = await football_data(code)
            rows = [[InlineKeyboardButton(f'{m["home"]} vs {m["away"]} · {when(m["utc"])}',
                                          callback_data=f'fx:{code}:{m["id"]}')] for m in up[:10]]
            text = f"{e(LEAGUES[code])}: upcoming matches" if rows else f"No upcoming {e(LEAGUES[code])} matches this week."
            await safe_edit(q, text, InlineKeyboardMarkup(rows + [back_row("sp:fb")]))
        elif d.startswith("fx:"):
            _, code, mid = d.split(":")
            await safe_edit(q, "⏳ Crunching the numbers…")
            p = await football_pred(code, mid)
            if not p:
                await safe_edit(q, "Not enough data for this match yet.", InlineKeyboardMarkup([back_row(f"lg:{code}")]))
            else:
                await asyncio.to_thread(log_preds, [p])
                await safe_edit(q, await card(p), InlineKeyboardMarkup([back_row(f"lg:{code}")]))
        elif d == "sp:nba":
            _, up = await nba_data()
            rows = [[InlineKeyboardButton(f'{g["away"]} @ {g["home"]} · {when(g["utc"])}',
                                          callback_data=f'nb:{g["id"]}')] for g in up[:10]]
            await safe_edit(q, "🏀 Upcoming NBA games:" if rows else "No upcoming NBA games found.",
                            InlineKeyboardMarkup(rows + [back_row()]))
        elif d.startswith("nb:"):
            await safe_edit(q, "⏳ Crunching the numbers…")
            p = await nba_pred(d[3:])
            if not p:
                await safe_edit(q, "Not enough data for this game yet.", InlineKeyboardMarkup([back_row("sp:nba")]))
            else:
                await asyncio.to_thread(log_preds, [p])
                await safe_edit(q, await card(p), InlineKeyboardMarkup([back_row("sp:nba")]))
    except Exception as ex:
        log.exception("button failed: %s", ex)
        await safe_edit(q, "😕 Something went wrong fetching data. Please try again in a minute.",
                        InlineKeyboardMarkup([back_row()]))


# ───────────────────────── ACCURACY TRACKER ─────────────────────────
async def fetch_result(key):
    """Returns (home_score, away_score) if the match is finished, else None."""
    parts = key.split(":")
    if parts[0] == "fb":
        data = await fd_get(f"/matches/{parts[2]}")
        if data.get("status") != "FINISHED":
            return None
        ft = data["score"]["fullTime"]
        if ft["home"] is None or ft["away"] is None:
            return None
        return ft["home"], ft["away"]
    async with httpx.AsyncClient(timeout=25) as c:
        r = await c.get("https://site.api.espn.com/apis/site/v2/sports/basketball/nba/summary",
                        params={"event": parts[1]})
    r.raise_for_status()
    comp = r.json()["header"]["competitions"][0]
    if not comp["status"]["type"]["completed"]:
        return None
    sc = {t["homeAway"]: int(float(t["score"])) for t in comp["competitors"]}
    return sc["home"], sc["away"]


def _pending(cutoff, limit):
    return run("SELECT key, home, away, pick FROM preds WHERE correct IS NULL "
               "AND home IS NOT NULL AND kickoff < ? ORDER BY kickoff LIMIT ?",
               (cutoff, limit), "all")


def _save_result(key, outcome, correct):
    run("UPDATE preds SET outcome=?, correct=? WHERE key=?", (outcome, correct, key))


async def settle(limit=8):
    """Check finished matches and mark logged picks right or wrong."""
    cutoff = (datetime.now(timezone.utc) - timedelta(hours=3)).isoformat()
    rows = await asyncio.to_thread(_pending, cutoff, limit)
    for key, home, away, pick in rows:
        try:
            res = await fetch_result(key)
        except Exception as ex:
            log.warning("settle %s failed: %s", key, ex)
            continue
        if not res:
            continue
        hs, as_ = res
        actual = f"{home} win" if hs > as_ else f"{away} win" if as_ > hs else "Draw"
        await asyncio.to_thread(_save_result, key, f"{hs}-{as_}", int(actual == pick))


def record_text():
    rows = run("SELECT sport, prob, correct, kickoff FROM preds WHERE correct IS NOT NULL", fetch="all")
    pending = run("SELECT COUNT(*) FROM preds WHERE correct IS NULL", fetch="one")[0]
    if not rows:
        return ("📈 <b>Track record</b>\n\nNo finished picks yet. Results are checked automatically "
                f"after matches end. ({pending} picks waiting.)")

    def line(label, subset):
        if not subset:
            return None
        hit = sum(r[2] for r in subset)
        avg = sum(r[1] for r in subset) / len(subset)
        return f"{label}: <b>{hit}/{len(subset)}</b> ({hit / len(subset) * 100:.0f}%) · model expected {avg * 100:.0f}%"

    month_ago = (datetime.now(timezone.utc) - timedelta(days=30)).isoformat()
    parts = [
        line("All picks", rows),
        line("⚽ Football", [r for r in rows if r[0] == "football"]),
        line("🏀 NBA", [r for r in rows if r[0] == "nba"]),
        line("💪 High confidence (55%+)", [r for r in rows if r[1] >= 0.55]),
        line("🗓 Last 30 days", [r for r in rows if r[3] >= month_ago]),
    ]
    body = "\n".join(x for x in parts if x)
    return (f"📈 <b>Track record</b>\n\n{body}\n\n"
            f"⏳ {pending} picks still waiting for results.\n"
            "\"Model expected\" is the average confidence. If it matches the real %, the model is well calibrated.\n\n"
            + DISCLAIMER)


async def cmd_record(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await settle()
    await update.message.reply_text(await asyncio.to_thread(record_text), parse_mode=ParseMode.HTML)


# ───────────────────────── BACKGROUND TASKS ─────────────────────────
_tick_busy = False
_last_settle = 0.0


async def tick(bot=None):
    """Refresh data caches and settle finished picks. Safe to call often."""
    global _tick_busy, _last_settle
    if _tick_busy:
        return
    _tick_busy = True
    try:
        for code in LEAGUES:
            try:
                await football_data(code)
            except Exception as ex:
                log.warning("warm %s failed: %s", code, ex)
        try:
            await nba_data()
        except Exception as ex:
            log.warning("warm nba failed: %s", ex)
        if time.time() - _last_settle > 2 * 3600:
            _last_settle = time.time()
            await settle()
    finally:
        _tick_busy = False


async def daily_broadcast(bot):
    today = datetime.now(TZ).date().isoformat()
    if await asyncio.to_thread(meta_get, "last_daily") == today:
        return  # already sent today (protects against double cron calls)
    await asyncio.to_thread(meta_set, "last_daily", today)
    text = "☀️ <b>Good morning!</b>\n\n" + await picks_text()
    for chat_id in await asyncio.to_thread(sub_all):
        try:
            await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)
        except Exception as ex:
            log.warning("send to %s failed: %s", chat_id, ex)
        await asyncio.sleep(0.05)


async def job_tick(ctx: ContextTypes.DEFAULT_TYPE):
    await tick()


async def job_daily(ctx: ContextTypes.DEFAULT_TYPE):
    await daily_broadcast(ctx.bot)


# ───────────────────────── APP SETUP ─────────────────────────
def build_app(web=False):
    if not TELEGRAM_TOKEN:
        raise SystemExit("Set TELEGRAM_TOKEN")
    b = Application.builder().token(TELEGRAM_TOKEN).concurrent_updates(True)
    if web:
        b = b.updater(None)  # we feed updates in ourselves from the webhook
    app = b.build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("today", cmd_today))
    app.add_handler(CommandHandler("subscribe", cmd_sub))
    app.add_handler(CommandHandler("unsubscribe", cmd_unsub))
    app.add_handler(CommandHandler("record", cmd_record))
    app.add_handler(CallbackQueryHandler(on_button))
    return app


def make_web_app():
    """Webhook mode for Render: Telegram calls us, we never poll."""
    import contextlib
    from starlette.applications import Starlette
    from starlette.responses import PlainTextResponse, Response
    from starlette.routing import Route

    if not SECRET:
        raise SystemExit("Set SECRET (any random letters/numbers) for web mode")
    ptb = build_app(web=True)
    base = os.getenv("BASE_URL") or os.getenv("RENDER_EXTERNAL_URL", "")
    bg = set()

    @contextlib.asynccontextmanager
    async def lifespan(_):
        await asyncio.to_thread(init_db)
        await ptb.initialize()
        await ptb.start()
        if base:
            await ptb.bot.set_webhook(f"{base.rstrip('/')}/webhook", secret_token=SECRET,
                                      allowed_updates=["message", "callback_query"])
            log.info("Webhook set to %s/webhook", base.rstrip("/"))
        else:
            log.warning("No BASE_URL / RENDER_EXTERNAL_URL: webhook not set")
        yield
        await ptb.stop()
        await ptb.shutdown()

    async def home(request):
        return PlainTextResponse("ok")

    async def webhook(request):
        if request.headers.get("X-Telegram-Bot-Api-Secret-Token") != SECRET:
            return Response(status_code=403)
        update = Update.de_json(await request.json(), ptb.bot)
        await ptb.update_queue.put(update)  # reply instantly, process in background
        return Response()

    async def cron(request):
        if request.query_params.get("key") != SECRET:
            return Response(status_code=403)
        fn = {"tick": tick, "daily": daily_broadcast}.get(request.path_params["task"])
        if not fn:
            return Response(status_code=404)
        t = asyncio.create_task(fn(ptb.bot))
        bg.add(t)
        t.add_done_callback(bg.discard)
        return PlainTextResponse("started")

    return Starlette(
        routes=[Route("/", home), Route("/webhook", webhook, methods=["POST"]),
                Route("/cron/{task}", cron)],
        lifespan=lifespan,
    )


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "web":
        import uvicorn
        uvicorn.run(make_web_app(), host="0.0.0.0", port=int(os.getenv("PORT", "10000")))
        return
    # Local testing mode (polling). Do NOT use this while the Render version is live.
    init_db()
    app = build_app(web=False)
    app.job_queue.run_repeating(job_tick, interval=30 * 60, first=5)
    app.job_queue.run_daily(job_daily, time=dtime(DAILY_HOUR, 0, tzinfo=TZ))
    app.run_polling()


if __name__ == "__main__":
    main()
