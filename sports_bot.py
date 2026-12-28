"""
Sports Predictions Telegram Bot
Football (top leagues + more) and Basketball (NBA, NCAA).
Stats models (Poisson / Elo) give the numbers. Claude (optional) writes the reasoning.
Runs on Render in webhook mode (python sports_bot.py web) or locally with polling.
"""
import asyncio
import base64
import difflib
import html
import json
import logging
import math
import os
import re
import sqlite3
import sys
import time
import unicodedata
from collections import defaultdict
from datetime import date, datetime, time as dtime, timedelta, timezone
from urllib.parse import quote
from zoneinfo import ZoneInfo

import httpx
from dotenv import load_dotenv
from telegram import InlineKeyboardButton as Btn, InlineKeyboardMarkup, Update
from telegram.constants import ParseMode
from telegram.error import BadRequest
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler, ContextTypes,
                          MessageHandler, filters)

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
CHANNEL_ID = os.getenv("CHANNEL_ID", "")  # optional public channel for daily picks, e.g. @MyPicksChannel
ADMIN_ID = os.getenv("ADMIN_ID", "")  # your Telegram ID (send /myid to the bot); unlocks /stats
TZ = ZoneInfo("Africa/Lagos")

# Football from football-data.org (needs FOOTBALL_DATA_KEY)
FD_LEAGUES = {
    "PL": "🏴 Premier League",
    "PD": "🇪🇸 La Liga",
    "SA": "🇮🇹 Serie A",
    "BL1": "🇩🇪 Bundesliga",
    "FL1": "🇫🇷 Ligue 1",
    "CL": "🏆 Champions League",
}
# Football from ESPN's public feed (no key): code -> (espn slug, display name)
ESPN_FB = {
    "UEL": ("uefa.europa", "🏆 Europa League"),
    "ELC": ("eng.2", "🏴 Championship"),
    "EL1": ("eng.3", "🏴 League One"),
    "DED": ("ned.1", "🇳🇱 Eredivisie"),
    "PPL": ("por.1", "🇵🇹 Liga Portugal"),
    "TSL": ("tur.1", "🇹🇷 Super Lig"),
    "SPL": ("ksa.1", "🇸🇦 Saudi Pro League"),
    "SCO": ("sco.1", "⚽ Scottish Premiership"),
    "BEL": ("bel.1", "🇧🇪 Belgian Pro League"),
}
LEAGUE_NAMES = {**FD_LEAGUES, **{c: v[1] for c, v in ESPN_FB.items()}}
CUP_CODES = {"CL", "UEL"}  # teams play few games here, so predictions are rougher

ESPN_BASE = "https://site.api.espn.com/apis/site/v2/sports"
# Basketball from ESPN: code -> (path, name, settings)
ESPN_BB = {
    "NBA": ("basketball/nba", "🏀 NBA",
            {"start": (10, 1), "k": 20.0, "hfa": 100.0, "elo_pt": 28.0, "sd": 19.0, "extra": None}),
    "NCAAM": ("basketball/mens-college-basketball", "🎓 NCAA Men",
              {"start": (11, 1), "k": 32.0, "hfa": 110.0, "elo_pt": 25.0, "sd": 16.0,
               "extra": {"groups": "50", "limit": "400"}}),
    "NCAAW": ("basketball/womens-college-basketball", "🎓 NCAA Women",
              {"start": (11, 1), "k": 32.0, "hfa": 110.0, "elo_pt": 25.0, "sd": 14.0,
               "extra": {"groups": "50", "limit": "400"}}),
}
BB_LIST_HOURS = 48
PER_PAGE = 8
DISCLAIMER = "⚠️ Estimates, not guarantees. No tip wins every time. Bet responsibly (18+)."

logging.basicConfig(format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO)
log = logging.getLogger("sportsbot")


# ───────────────────────── STORAGE ─────────────────────────
# Postgres if DATABASE_URL is set (needed on Render free, whose disk is wiped on restart).
# Otherwise a local SQLite file (fine for testing on your phone/PC).
def use_pg():
    return DATABASE_URL.startswith("postgres")


def run(sql, params=(), fetch=None):
    if use_pg():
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
    if use_pg():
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
    run("CREATE TABLE IF NOT EXISTS users (chat_id BIGINT PRIMARY KEY, joined TEXT)")
    run("""CREATE TABLE IF NOT EXISTS preds (
            key TEXT PRIMARY KEY, sport TEXT, league TEXT, match TEXT,
            kickoff TEXT, pick TEXT, prob REAL, created TEXT)""")
    for col, typ in (("home", "TEXT"), ("away", "TEXT"), ("outcome", "TEXT"),
                     ("correct", "INTEGER"), ("market", "TEXT")):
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


def user_add(chat_id):
    run("INSERT INTO users (chat_id, joined) VALUES (?, ?) ON CONFLICT DO NOTHING",
        (chat_id, datetime.now(timezone.utc).isoformat()))


def stats_text():
    users = run("SELECT COUNT(*) FROM users", fetch="one")[0]
    subs = run("SELECT COUNT(*) FROM subs", fetch="one")[0]
    total = run("SELECT COUNT(*) FROM preds", fetch="one")[0]
    done, hit = run("SELECT COUNT(*), COALESCE(SUM(correct), 0) FROM preds WHERE correct IS NOT NULL",
                    fetch="one")
    rate = f"{hit / done * 100:.0f}%" if done else "n/a"
    return (f"📊 <b>Bot stats</b>\n\n👥 People who pressed /start since this update: <b>{users}</b>\n"
            f"🔔 Daily tips subscribers: <b>{subs}</b>\n🎯 Picks logged: <b>{total}</b>\n"
            f"✅ Picks settled: <b>{done}</b> (hit rate {rate})")


def meta_get(k):
    row = run("SELECT v FROM meta WHERE k=?", (k,), "one")
    return row[0] if row else None


def meta_set(k, v):
    run("INSERT INTO meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v", (k, v))


def log_preds(preds):
    """Save each shown pick (best pick, plus the safer option) so accuracy can be tracked."""
    now = datetime.now(timezone.utc).isoformat()
    rows = []
    for p in preds:
        base = (p["sport"], p["league"], f'{p["home"]} vs {p["away"]}', p["utc"].isoformat())
        rows.append((p["key"],) + base + (p["pick"], p["pick_p"], now, p["home"], p["away"], p["pick_code"]))
        if p.get("safe_code"):
            rows.append((p["key"] + ":safe",) + base + (p["safe"], p["safe_p"], now, p["home"], p["away"],
                                                        p["safe_code"]))
    run_many(
        "INSERT INTO preds (key,sport,league,match,kickoff,pick,prob,created,home,away,market) "
        "VALUES (?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT DO NOTHING", rows)


# ───────────────────────── MODELS ─────────────────────────
def _pois(k, lam):
    return math.exp(-lam) * lam**k / math.factorial(k)


def _ncdf(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def fit_football(matches, half_life=120.0, prior=4.0):
    """Attack/defence strengths from goals, recent games weigh more, shrunk toward average."""
    now = datetime.now(timezone.utc)
    gf, ga, w, cnt = defaultdict(float), defaultdict(float), defaultdict(float), defaultdict(int)
    hg = ag = tw = 0.0
    for m in matches:
        age = max((now - m["utc"]).total_seconds() / 86400, 0)
        wt = 0.5 ** (age / half_life)
        h, a = m["home"], m["away"]
        gf[h] += wt * m["hg"]; ga[h] += wt * m["ag"]; w[h] += wt; cnt[h] += 1
        gf[a] += wt * m["ag"]; ga[a] += wt * m["hg"]; w[a] += wt; cnt[a] += 1
        hg += wt * m["hg"]; ag += wt * m["ag"]; tw += wt
    if tw < 5:
        return None
    home_avg, away_avg = hg / tw, ag / tw
    avg = (home_avg + away_avg) / 2
    att = {t: (gf[t] + prior * avg) / ((w[t] + prior) * avg) for t in w}
    dfn = {t: (ga[t] + prior * avg) / ((w[t] + prior) * avg) for t in w}
    return {"att": att, "dfn": dfn, "home": home_avg, "away": away_avg, "cnt": dict(cnt)}


def predict_football(fit, home, away):
    """Poisson goals model with a small Dixon-Coles fix so low scores and draws are not under-rated."""
    lh = fit["home"] * fit["att"].get(home, 1.0) * fit["dfn"].get(away, 1.0)
    la = fit["away"] * fit["att"].get(away, 1.0) * fit["dfn"].get(home, 1.0)
    rho = -0.08
    ph = pd = pa = o15 = o25 = o35 = btts = bo25 = tot = 0.0
    scores = []
    for i in range(11):
        for j in range(11):
            p = _pois(i, lh) * _pois(j, la)
            if i == 0 and j == 0:
                p *= 1 - lh * la * rho
            elif i == 0 and j == 1:
                p *= 1 + lh * rho
            elif i == 1 and j == 0:
                p *= 1 + la * rho
            elif i == 1 and j == 1:
                p *= 1 - rho
            tot += p
            scores.append((p, i, j))
            if i > j: ph += p
            elif i == j: pd += p
            else: pa += p
            g = i + j
            if g > 1: o15 += p
            if g > 2: o25 += p
            if g > 3: o35 += p
            if i > 0 and j > 0: btts += p
            if i > 0 and j > 0 and g > 2: bo25 += p
    scores.sort(reverse=True)
    # first half: about 45% of the goals come before the break (rough, same Poisson idea)
    h1h, h1a = lh * H1_SHARE, la * H1_SHARE
    h1_draw = sum(_pois(k, h1h) * _pois(k, h1a) for k in range(9))
    h1_btts = (1 - math.exp(-h1h)) * (1 - math.exp(-h1a))
    return {
        "p_home": ph / tot, "p_draw": pd / tot, "p_away": pa / tot,
        "xg_h": lh, "xg_a": la, "over15": o15 / tot, "over25": o25 / tot, "over35": o35 / tot,
        "btts": btts / tot, "btts_o25": bo25 / tot, "h1_draw": h1_draw, "h1_btts": h1_btts,
        "scores": [(f"{i}-{j}", p / tot) for p, i, j in scores[:3]],
    }


H1_SHARE = 0.45  # share of full-time goals expected in the 1st half (rough)
# volatile markets: key -> (button label, name, probability field, "strong" level)
VOLATILE = {
    "X": ("🤝 Draw", "Draw", "p_draw", 0.30),
    "GG": ("⚽⚽ GG", "Both teams score", "btts", 0.60),
    "GGO": ("🔥 GG + 3 goals", "GG and Over 2.5", "btts_o25", 0.42),
    "H1X": ("⏱ 1H draw", "1st half draw", "h1_draw", 0.50),
    "H1G": ("⏱ 1H GG", "GG in 1st half", "h1_btts", 0.17),
}
MAIN_MARKETS = ("H", "A", "O25", "U25", "BY", "BN")  # candidates for the best pick
SAFE_MARKETS = ("O15", "U35", "1X", "X2")  # safer, usually lower-paying options


def football_markets(p, home, away):
    return {
        "H": (f"{home} win", p["p_home"]),
        "A": (f"{away} win", p["p_away"]),
        "X": ("Draw", p["p_draw"]),
        "O25": ("Over 2.5 goals", p["over25"]),
        "U25": ("Under 2.5 goals", 1 - p["over25"]),
        "BY": ("Both teams to score: Yes", p["btts"]),
        "BN": ("Both teams to score: No", 1 - p["btts"]),
        "O15": ("Over 1.5 goals", p["over15"]),
        "U35": ("Under 3.5 goals", 1 - p["over35"]),
        "1X": (f"{home} or draw", p["p_home"] + p["p_draw"]),
        "X2": (f"Draw or {away}", p["p_draw"] + p["p_away"]),
    }


def eval_market(code, hs, as_):
    t = hs + as_
    return {"H": hs > as_, "A": as_ > hs, "X": hs == as_, "O15": t >= 2, "O25": t >= 3, "U25": t <= 2,
            "U35": t <= 3, "BY": hs > 0 and as_ > 0, "BN": hs == 0 or as_ == 0,
            "1X": hs >= as_, "X2": as_ >= hs}[code]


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
    pts = 0.0
    for g in sorted(games, key=lambda g: g["utc"]):
        h, a = g["home"], g["away"]
        pf[h] += g["hs"]; pa[h] += g["as"]; n[h] += 1
        pf[a] += g["as"]; pa[a] += g["hs"]; n[a] += 1
        pts += g["hs"] + g["as"]
        mov = g["hs"] - g["as"]
        if mov == 0:
            continue
        adv = 0.0 if g.get("neutral") else hfa
        diff = r[h] + adv - r[a]
        exp_h = 1 / (1 + 10 ** (-diff / 400))
        res = 1.0 if mov > 0 else 0.0
        win_diff = diff if mov > 0 else -diff
        mult = ((abs(mov) + 3) ** 0.8) / (7.5 + 0.006 * win_diff)
        delta = k * mult * (res - exp_h)
        r[h] += delta; r[a] -= delta
    avg = pts / (2 * len(games)) if games else 110.0
    return {"r": r, "pf": pf, "pa": pa, "n": n, "hfa": hfa, "avg": avg}


def ladder(mean, sd, step=2.0, n=7):
    """Over probabilities at lines around the expected value (lines end in .5)."""
    c = math.floor(mean) + 0.5
    half = n // 2
    return [(c + step * i, 1 - _ncdf((c + step * i - mean) / sd)) for i in range(-half, half + 1)]


def predict_nba(elo, home, away, cfg, neutral=False):
    """Basketball: Elo for who wins, team scoring rates for total points and halves."""
    r = elo["r"]
    adv = 0.0 if neutral else elo["hfa"]
    diff = r[home] + adv - r[away]
    p_home = min(max(1 / (1 + 10 ** (-diff / 400)), 0.04), 0.93)
    avg, kk = elo["avg"], 4.0

    def rate(t, d):
        return (d[t] + kk * avg) / (elo["n"][t] + kk)

    total = (rate(home, elo["pf"]) + rate(away, elo["pa"]) + rate(away, elo["pf"]) + rate(home, elo["pa"])) / 2
    sd = cfg["sd"]
    th = (rate(home, elo["pf"]) + rate(away, elo["pa"])) / 2  # expected points of each team
    ta = (rate(away, elo["pf"]) + rate(home, elo["pa"])) / 2
    return {"team_h": th, "team_a": ta,
            "ladder_th": ladder(th, sd * 0.72, 2.0, 5), "ladder_ta": ladder(ta, sd * 0.72, 2.0, 5),
            "p_home": p_home, "p_away": 1 - p_home, "margin": diff / cfg["elo_pt"], "total": total,
            "ladder": ladder(total, sd), "ladder_h1": ladder(0.49 * total, sd * 0.72, 2.0, 5),
            "ladder_h2": ladder(0.51 * total, sd * 0.72, 2.0, 5)}


# ───────────────────────── DATA PROVIDERS ─────────────────────────
_cache = {}
_locks = defaultdict(asyncio.Lock)
_fd_lock = asyncio.Lock()
_fd_last = 0.0


async def cached(key, ttl, fn):
    hit = _cache.get(key)
    if hit and time.time() - hit[0] < ttl:
        return hit[1]
    async with _locks[key]:  # one loader at a time per key
        hit = _cache.get(key)
        if hit and time.time() - hit[0] < ttl:
            return hit[1]
        val = await fn()
        _cache[key] = (time.time(), val)
        return val


def _parse_utc(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


# ---- football-data.org (6 big competitions) ----
async def fd_get(path, params=None):
    """Free tier = 10 req/min, so we space calls out."""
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


def _team(t):
    return t.get("shortName") or t.get("name") or "?"


async def fd_football(code):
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

    return await cached(f"fd:{code}", 30 * 60, load)


# ---- ESPN public feed (more football leagues, NBA, NCAA) ----
_espn_days = {}  # (path, yyyymmdd) -> matches for finished past days, so we only ask ESPN once
_SKIP_STATUS = ("STATUS_POSTPONED", "STATUS_CANCELED", "STATUS_CANCELLED", "STATUS_SUSPENDED")


def _parse_espn(events):
    out = []
    for ev in events:
        try:
            comp = ev["competitions"][0]
            st = comp["status"]["type"]
            if st.get("name") in _SKIP_STATUS:
                continue
            t = {x["homeAway"]: x for x in comp["competitors"]}
            h, a = t["home"], t["away"]
            out.append({
                "id": str(ev["id"]), "utc": _parse_utc(ev["date"]),
                "home": h["team"]["displayName"], "away": a["team"]["displayName"],
                "done": bool(st.get("completed")),
                "hs": int(float(h.get("score") or 0)), "as": int(float(a.get("score") or 0)),
                "neutral": bool(comp.get("neutralSite")),
            })
        except (KeyError, IndexError, ValueError, TypeError):
            continue
    return out


async def espn_matches(path, days, extra=None):
    """One request per day (ESPN refuses big date ranges). Finished past days are remembered."""
    today = datetime.now(timezone.utc).date()
    sem = asyncio.Semaphore(8)
    async with httpx.AsyncClient(timeout=30) as c:
        async def one(day):
            ymd = day.strftime("%Y%m%d")
            hit = _espn_days.get((path, ymd))
            if hit is not None:
                return hit
            url = f"{ESPN_BASE}/{path}/scoreboard"
            async with sem:
                r = await c.get(url, params={"dates": ymd, **(extra or {})})
                if r.status_code == 400 and extra:
                    r = await c.get(url, params={"dates": ymd})
                r.raise_for_status()
            parsed = _parse_espn(r.json().get("events", []))
            if day <= today - timedelta(days=2):
                _espn_days[(path, ymd)] = parsed
            return parsed

        results = await asyncio.gather(*[one(d) for d in days], return_exceptions=True)
    good = [r for r in results if not isinstance(r, Exception)]
    if days and not good:
        raise results[0]
    if len(good) < len(results):
        log.warning("ESPN %s: %s of %s days failed to load", path, len(results) - len(good), len(results))
    seen, out = set(), []
    for res in good:
        for m in res:
            if m["id"] not in seen:
                seen.add(m["id"])
                out.append(m)
    return out


async def espn_football(code):
    path = f"soccer/{ESPN_FB[code][0]}"

    async def load():
        now = datetime.now(timezone.utc)
        today = now.date()
        recent = await espn_matches(path, [today + timedelta(days=i) for i in range(-1, 5)])
        upcoming = sorted(
            [{"id": m["id"], "home": m["home"], "away": m["away"], "utc": m["utc"]}
             for m in recent if not m["done"] and m["utc"] > now], key=lambda m: m["utc"])
        if not upcoming:  # nothing coming up: skip the heavy history download
            return [], []
        older = await espn_matches(path, [today - timedelta(days=i) for i in range(2, 91)])
        finished, seen = [], set()
        for m in recent + older:
            if m["done"] and m["id"] not in seen:
                seen.add(m["id"])
                finished.append({"home": m["home"], "away": m["away"], "hg": m["hs"], "ag": m["as"],
                                 "utc": m["utc"]})
        return finished, upcoming

    return await cached(f"fe:{code}", 30 * 60, load)


async def football_data(code):
    return await (fd_football(code) if code in FD_LEAGUES else espn_football(code))


async def bb_data(code):
    path, _, cfg = ESPN_BB[code]

    async def load():
        now = datetime.now(timezone.utc)
        today = now.date()
        sm, sd = cfg["start"]
        start = date(today.year if (today.month, today.day) >= (sm, sd) else today.year - 1, sm, sd)
        start = max(start, today - timedelta(days=150))
        end = today + timedelta(days=3)
        days = [start + timedelta(days=i) for i in range((end - start).days + 1)]
        ms = await espn_matches(path, days, cfg["extra"])
        finished = [{"home": m["home"], "away": m["away"], "hs": m["hs"], "as": m["as"], "utc": m["utc"],
                     "neutral": m["neutral"]} for m in ms if m["done"]]
        upcoming = sorted([{"id": m["id"], "home": m["home"], "away": m["away"], "utc": m["utc"],
                            "neutral": m["neutral"]} for m in ms if not m["done"] and m["utc"] > now],
                          key=lambda m: m["utc"])
        return finished, upcoming

    return await cached(f"bb:{code}", 30 * 60, load)


async def bb_model(code):
    cfg = ESPN_BB[code][2]

    async def load():
        fin, _ = await bb_data(code)
        return build_elo(fin, k=cfg["k"], hfa=cfg["hfa"])

    return await cached(f"bbm:{code}", 30 * 60, load)


async def fb_fit(code):
    async def load():
        fin, _ = await football_data(code)
        return fit_football(fin), fin

    return await cached(f"fit:{code}", 30 * 60, load)


# ───────────────────────── PREDICTION SERVICE ─────────────────────────
def _label(p):
    return "High" if p >= 0.65 else "Medium" if p >= 0.55 else "Low"


async def football_pred(code, match_id):
    _, upcoming = await football_data(code)
    m = next((x for x in upcoming if x["id"] == match_id), None)
    fit, finished = await fb_fit(code)
    if not m or not fit:
        return None
    p = predict_football(fit, m["home"], m["away"])
    mk = football_markets(p, m["home"], m["away"])
    best = max(MAIN_MARKETS, key=lambda c: mk[c][1])
    safe = max(SAFE_MARKETS, key=lambda c: mk[c][1])
    games = min(fit["cnt"].get(m["home"], 0), fit["cnt"].get(m["away"], 0))
    prefix = "fb" if code in FD_LEAGUES else "fe"
    p.update({
        "sport": "football", "league": LEAGUE_NAMES[code], "key": f"{prefix}:{code}:{match_id}",
        "home": m["home"], "away": m["away"], "utc": m["utc"],
        "pick": mk[best][0], "pick_p": mk[best][1], "pick_code": best,
        "safe": mk[safe][0], "safe_p": mk[safe][1], "safe_code": safe,
        "form_h": form_string(finished, m["home"]), "form_a": form_string(finished, m["away"]),
        "limited": games < 3 or (code in CUP_CODES and games < 6),
    })
    return p


async def bb_pred(code, game_id):
    cfg = ESPN_BB[code][2]
    fin, upcoming = await bb_data(code)
    g = next((x for x in upcoming if x["id"] == game_id), None)
    if not g or len(fin) < 20:
        return None
    elo = await bb_model(code)
    p = predict_nba(elo, g["home"], g["away"], cfg, g.get("neutral", False))
    if p["p_home"] >= 0.5:
        team, pick_p, pcode = g["home"], p["p_home"], "H"
    else:
        team, pick_p, pcode = g["away"], p["p_away"], "A"
    p.update({"sport": "basketball", "league": ESPN_BB[code][1], "key": f"bb:{code}:{game_id}",
              "home": g["home"], "away": g["away"], "utc": g["utc"], "pick": f"{team} win",
              "pick_p": pick_p, "pick_code": pcode,
              "limited": min(elo["n"][g["home"]], elo["n"][g["away"]]) < 4})
    return p


async def football_next_hours(hours):
    now = datetime.now(timezone.utc)
    limit = now + timedelta(hours=hours)
    out = []
    for code in LEAGUE_NAMES:
        try:
            _, up = await football_data(code)
        except Exception as ex:
            log.warning("league %s failed: %s", code, ex)
            continue
        out += [(code, m) for m in up if now < m["utc"] <= limit]
    out.sort(key=lambda x: x[1]["utc"])
    return out


async def volatile_rows(hours=24):
    """Every football match in the next hours with its volatile-market chances."""
    out = []
    fits = {}
    for code, m in await football_next_hours(hours):
        try:
            if code not in fits:
                fits[code] = await fb_fit(code)
            fit = fits[code][0]
            if not fit:
                continue
            p = predict_football(fit, m["home"], m["away"])
            p.update({"home": m["home"], "away": m["away"], "utc": m["utc"], "league": LEAGUE_NAMES[code]})
            out.append(p)
        except Exception as ex:
            log.warning("volatile %s failed: %s", code, ex)
    return out


async def bb_next_hours(code, hours):
    now = datetime.now(timezone.utc)
    _, up = await bb_data(code)
    return [(code, g) for g in up if now < g["utc"] <= now + timedelta(hours=hours)]


async def bb_all_next_hours(hours):
    out = []
    for code in ESPN_BB:
        try:
            out += await bb_next_hours(code, hours)
        except Exception as ex:
            log.warning("basketball %s failed: %s", code, ex)
    out.sort(key=lambda x: x[1]["utc"])
    return out


async def top_picks(hours=36):
    fb, bb = [], []
    for code, m in await football_next_hours(hours):
        p = await football_pred(code, m["id"])
        if p and not p["limited"]:
            fb.append(p)
    for code in ESPN_BB:
        try:
            games = await bb_next_hours(code, hours)
        except Exception as ex:
            log.warning("basketball %s failed: %s", code, ex)
            continue
        for _, g in games:
            p = await bb_pred(code, g["id"])
            if p and not p["limited"]:
                bb.append(p)
    fb.sort(key=lambda p: p["pick_p"], reverse=True)
    bb.sort(key=lambda p: p["pick_p"], reverse=True)
    return sorted(fb[:4] + bb[:3], key=lambda p: p["pick_p"], reverse=True)


async def all_picks(hours=36):
    """Every upcoming match with enough data (football + basketball), cached for 10 minutes."""
    async def load():
        out = []
        for code, m in await football_next_hours(hours):
            try:
                p = await football_pred(code, m["id"])
            except Exception as ex:
                log.warning("pred %s failed: %s", code, ex)
                continue
            if p and not p["limited"]:
                out.append(p)
        for code in ESPN_BB:
            try:
                games = await bb_next_hours(code, hours)
            except Exception as ex:
                log.warning("basketball %s failed: %s", code, ex)
                continue
            for _, g in games:
                p = await bb_pred(code, g["id"])
                if p and not p["limited"]:
                    out.append(p)
        return out
    return await cached(f"allpicks:{hours}", 600, load)


TIERS = {"h": ("💪 High", 0.65, 1.01), "m": ("👍 Medium", 0.55, 0.65), "l": ("⚠️ Low", 0.0, 0.55)}


def slip_legs(picks, n, mode):
    """One leg per match. mode 's' = safest of best/safer pick, 'b' = best picks only."""
    cands = []
    for p in picks:
        leg = (p["pick_p"], p["pick"], p)
        if mode == "s" and p.get("safe") and p["safe_p"] > p["pick_p"]:
            leg = (p["safe_p"], p["safe"], p)
        cands.append(leg)
    cands.sort(key=lambda x: x[0], reverse=True)
    return cands[:n]


# ───────────────────────── AI EXPLANATION (optional) ─────────────────────────
_explain_cache = {}


def _fallback(p):
    if p["sport"] == "football":
        return (f'Model expects about {p["xg_h"]:.1f} goals for {p["home"]} and {p["xg_a"]:.1f} for '
                f'{p["away"]} ({p["xg_h"] + p["xg_a"]:.1f} in total). '
                f'Recent form: {p["home"]} {p["form_h"]}, {p["away"]} {p["form_a"]}.')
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
                     if isinstance(v, (int, float, str)) and k not in ("key",)}
            resp = await AsyncAnthropic(api_key=ANTHROPIC_API_KEY).messages.create(
                model=CLAUDE_MODEL, max_tokens=220,
                system=("You explain sports predictions to everyday Nigerian fans in simple, friendly "
                        "English. Use ONLY the numbers given. Max 3 short sentences, under 60 words. "
                        "Explain why the model likes the pick shown in 'pick'. "
                        "Never promise a win or say 'sure bet'."),
                messages=[{"role": "user", "content": f"Explain why the model likes this pick:\n{facts}"}],
            )
            text = resp.content[0].text.strip()
        except Exception as ex:
            log.warning("AI explain failed: %s", ex)
    _explain_cache[p["key"]] = text
    return text


# ───────────────────────── FORMATTING ─────────────────────────
def when(utc):
    return utc.astimezone(TZ).strftime("%a %d %b, %H:%M")


def e(s):
    return html.escape(str(s))


def pct(x):
    return f"{x * 100:.0f}%"


def ladder_block(title, rows):
    lines = [f'{"Line":<8}{"Over":>6}{"Under":>7}']
    for line, over in rows:
        lines.append(f"{line:<8.1f}{pct(over):>6}{pct(1 - over):>7}")
    # recommended pick: the side and line whose chance is closest to 65% (and at least 58%)
    opts = [(abs((o if o >= 0.5 else 1 - o) - 0.65), "Over" if o >= 0.5 else "Under",
             line, o if o >= 0.5 else 1 - o) for line, o in rows]
    _, side, line, pr = min(opts)
    tip = f"✅ Pick: <b>{side} {line:.1f}</b> ({pct(pr)})" if pr >= 0.58 else "➖ No clear pick here"
    return f"{title}\n<pre>" + "\n".join(lines) + f"</pre>\n{tip}"


async def card(p):
    why = await explain(p)
    home, away = e(p["home"]), e(p["away"])
    icon = "⚽" if p["sport"] == "football" else "🏀"
    out = [f"{icon} <b>{home} vs {away}</b>", f'{e(p["league"])} · {when(p["utc"])} (WAT)', ""]
    if p["sport"] == "football":
        scores = ", ".join(f"{s} ({pct(pr)})" for s, pr in p["scores"])
        out += [
            "📊 <b>Result chances</b>",
            f'{home} {pct(p["p_home"])} | Draw {pct(p["p_draw"])} | {away} {pct(p["p_away"])}',
            f'⚽ Expected goals: {p["xg_h"]:.1f} – {p["xg_a"]:.1f}',
            f"🔢 Likely scores: {scores}",
            f'📈 Form: {home} {p["form_h"]} | {away} {p["form_a"]}',
            "",
            "🎯 <b>Goals markets</b>",
            f'Over 1.5: {pct(p["over15"])} · Over 2.5: {pct(p["over25"])} · Over 3.5: {pct(p["over35"])}',
            f'Both teams score: Yes {pct(p["btts"])} · No {pct(1 - p["btts"])}',
            "",
            "🎲 <b>Volatile markets</b>",
            f'Draw {pct(p["p_draw"])} · GG+Over 2.5 {pct(p["btts_o25"])}',
            f'1st half: draw {pct(p["h1_draw"])} · GG {pct(p["h1_btts"])} (rough)',
        ]
    else:
        fav = p["home"] if p["margin"] >= 0 else p["away"]
        out += [
            "📊 <b>Win chances</b>",
            f'{home} {pct(p["p_home"])} | {away} {pct(p["p_away"])}',
            f'📏 Expected margin: {abs(p["margin"]):.1f} pts for {e(fav)}',
            f'🎯 Expected total points: {p["total"]:.0f}',
            "",
            ladder_block("📈 <b>Full game total points</b>", p["ladder"]),
            ladder_block(f'🏠 <b>{home} team points</b> (expected {p["team_h"]:.0f})', p["ladder_th"]),
            ladder_block(f'✈️ <b>{away} team points</b> (expected {p["team_a"]:.0f})', p["ladder_ta"]),
            ladder_block("⏱ <b>1st half total</b> (rough estimate)", p["ladder_h1"]),
            ladder_block("⏱ <b>2nd half total</b> (rough estimate)", p["ladder_h2"]),
            "✅ Pick = the side and line with about a 65% chance. If your bookmaker's line is worse for that "
            "side (a higher line for Over, a lower line for Under), look at the table for the line that matches.",
        ]
    out += ["", f'✅ <b>Best pick: {e(p["pick"])}</b> ({pct(p["pick_p"])} · {_label(p["pick_p"])} confidence)']
    if p.get("safe"):
        out.append(f'🛡 Safer option: {e(p["safe"])} ({pct(p["safe_p"])})')
    if p.get("limited"):
        out.append("⚠️ Little data on one of these teams, so treat this as rough.")
    out += ["", f"🧠 {e(why)}", "", DISCLAIMER]
    return "\n".join(out)


async def picks_text():
    picks = await top_picks()
    if not picks:
        return "No strong picks found in the next 36 hours (or data is still loading). Try again shortly."
    lines = ["🔥 <b>Best bets (next 36h)</b>\n"]
    for p in picks:
        icon = "⚽" if p["sport"] == "football" else "🏀"
        lines.append(f'{icon} <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
                     f'   {when(p["utc"])} · ✅ {e(p["pick"])} ({pct(p["pick_p"])})')
    await asyncio.to_thread(log_preds, picks)
    return "\n".join(lines) + f"\n\n{DISCLAIMER}"


# ───────────────────────── BOT UI ─────────────────────────
def main_menu(username=None):
    rows = [
        [Btn("⚽ Football", callback_data="sp:fb"), Btn("🏀 Basketball", callback_data="sp:bb")],
        [Btn("🔥 Best bets (next 36h)", callback_data="top")],
        [Btn("🧾 Slip builder", callback_data="sl:0:s"), Btn("🎯 By confidence", callback_data="cf:h:0")],
        [Btn("🎲 Volatile markets (draw, GG, 1st half)", callback_data="vo:X")],
        [Btn("📷 Scan screenshots", callback_data="scan")],
        [Btn("📈 Track record", callback_data="rec")],
        [Btn("🔔 Daily tips", callback_data="sub"), Btn("ℹ️ How it works", callback_data="how")],
    ]
    if username:
        link = f"https://t.me/{username}"
        text = "Free football and basketball predictions with win chances, goals markets and daily tips"
        rows.append([Btn("📤 Share this bot", url=f"https://t.me/share/url?url={quote(link)}&text={quote(text)}")])
    return InlineKeyboardMarkup(rows)


def back_row(target="menu"):
    return [Btn("⬅️ Back", callback_data=target)]


def paged(items, page, per=PER_PAGE):
    pages = max(1, math.ceil(len(items) / per))
    page = min(max(page, 0), pages - 1)
    return items[page * per:(page + 1) * per], page, pages


def list_view(items, page, prefix, back_cb, make_btn):
    chunk, page, pages = paged(items, page)
    rows = [[make_btn(it, page)] for it in chunk]
    nav = []
    if page > 0:
        nav.append(Btn("⬅️ Prev", callback_data=f"{prefix}:{page - 1}"))
    if page < pages - 1:
        nav.append(Btn("Next ➡️", callback_data=f"{prefix}:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append(back_row(back_cb))
    return InlineKeyboardMarkup(rows), page, pages


def fb_btn(it, src):
    """src remembers where the user came from: a<page> = all matches list, l<page> = league list."""
    code, m = it
    return Btn(f'{m["home"]} vs {m["away"]} · {when(m["utc"])}', callback_data=f'fx:{code}:{m["id"]}:{src}')


def bb_btn(it, page, src="l"):
    """src is 'a' (all-games list) or 'l' (competition list) so Back returns to the right place."""
    code, g = it
    tag = ESPN_BB[code][1].split()[0] + " " if src == "a" else ""
    return Btn(f'{tag}{g["away"]} @ {g["home"]} · {when(g["utc"])}',
               callback_data=f'nb:{code}:{g["id"]}:{src}{page}')


WELCOME = ("👋 <b>Welcome to the Sports Predictions Bot</b>\n\n"
           "Pick a sport and I'll show win chances, goals and points markets, a best pick and a "
           "plain-English reason.\n\n" + DISCLAIMER)

HOW = ("ℹ️ <b>How it works</b>\n\n"
       "⚽ Football: a goals model (Poisson) built from this season's results. Recent games count more.\n"
       "🏀 Basketball: Elo ratings for who wins, plus team scoring rates for total points.\n"
       "🎯 Best pick = the most likely of: result, over/under 2.5, both teams to score. "
       "Safer option = over 1.5, under 3.5 or double chance.\n"
       "⏱ Half-time basketball lines are rough estimates.\n"
       "🧠 AI turns the numbers into a short explanation.\n\n"
       "Higher chance usually means lower odds, because I don't see bookmaker odds. "
       "Every pick is logged so accuracy can be tracked (📈 Track record).\n\n" + DISCLAIMER)


async def safe_edit(q, text, markup=None):
    try:
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=markup,
                                  disable_web_page_preview=True)
    except BadRequest as ex:
        if "not modified" not in str(ex).lower():
            raise


async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        await asyncio.to_thread(user_add, update.effective_chat.id)
    except Exception as ex:
        log.warning("user_add failed: %s", ex)
    await update.message.reply_text(WELCOME, parse_mode=ParseMode.HTML, reply_markup=main_menu(ctx.bot.username))


async def cmd_myid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(f"Your Telegram ID is: {update.effective_user.id}")


async def cmd_stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    uid = str(update.effective_user.id)
    if not ADMIN_ID:
        await update.message.reply_text(
            f"Stats are not set up yet. Your Telegram ID is {uid}. In Render, add a variable "
            f"ADMIN_ID with that number, then redeploy.")
    elif uid != ADMIN_ID:
        await update.message.reply_text("Sorry, this command is only for the bot owner.")
    else:
        await update.message.reply_text(await asyncio.to_thread(stats_text), parse_mode=ParseMode.HTML)


async def cmd_today(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = await update.message.reply_text("⏳ Crunching today's numbers…")
    await msg.edit_text(await picks_text(), parse_mode=ParseMode.HTML)


async def cmd_sub(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await asyncio.to_thread(sub_add, update.effective_chat.id)
    await update.message.reply_text(
        f"🔔 Subscribed! Best bets arrive daily at {DAILY_HOUR}:00 (Lagos time). /unsubscribe to stop.")


async def cmd_unsub(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await asyncio.to_thread(sub_remove, update.effective_chat.id)
    await update.message.reply_text("🔕 Unsubscribed.")


async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    d = q.data or ""
    try:
        if d == "menu":
            await safe_edit(q, WELCOME, main_menu(ctx.bot.username))
        elif d == "how":
            await safe_edit(q, HOW, InlineKeyboardMarkup([back_row()]))
        elif d == "sub":
            await asyncio.to_thread(sub_add, q.message.chat_id)
            await safe_edit(q, f"🔔 Subscribed! Daily picks at {DAILY_HOUR}:00 Lagos time.\n/unsubscribe to stop.",
                            InlineKeyboardMarkup([back_row()]))
        elif d == "rec":
            await safe_edit(q, await asyncio.to_thread(record_text), record_kb())
        elif d.startswith("pk:"):
            _, kind, page = d.split(":")
            text, kb = await asyncio.to_thread(picks_page, kind, int(page))
            await safe_edit(q, text, kb)
        elif d == "top":
            await safe_edit(q, "⏳ Crunching the numbers…")
            await safe_edit(q, await picks_text(), InlineKeyboardMarkup([back_row()]))
        elif d == "scan":
            await safe_edit(q, SCAN_HELP, scan_kb())
        elif d.startswith("sc:"):
            chat = q.message.chat_id
            arg = d[3:]
            st = SCAN.get(chat)
            if arg == "clear":
                SCAN.pop(chat, None)
                await safe_edit(q, "🧹 Cleared. Send new screenshots whenever you like.", InlineKeyboardMarkup([back_row()]))
            elif not st or not st["items"]:
                await safe_edit(q, "No screenshots yet. " + SCAN_HELP, scan_kb())
            else:
                await ctx.bot.send_message(chat, "⏳ Rating all matches… (can take a minute)")
                if st["rated"] is None:
                    st["rated"] = await scan_rate(st["items"])
                rated, nomatch, norate = st["rated"]
                if not rated:
                    await ctx.bot.send_message(chat, scan_text(rated, nomatch, norate, 0), parse_mode=ParseMode.HTML,
                                               reply_markup=scan_kb())
                else:
                    n = int(arg) if arg.isdigit() else 0
                    await send_long(ctx.bot, chat, scan_text(rated, nomatch, norate, n), scan_kb())
        elif d.startswith("sl:"):
            _, n, mode = d.split(":")
            n = int(n)
            mode = mode if mode in ("s", "b") else "s"
            if n == 0:
                kb = [[Btn(f"{k} legs", callback_data=f"sl:{k}:{mode}") for k in (2, 3, 4, 5)], back_row()]
                await safe_edit(q, "🧾 <b>Slip builder</b>\n\nHow many legs? The bot picks the most likely "
                                   "matches from the next 36 hours, one leg per match.\n\nFewer legs = "
                                   "better chance of winning.", InlineKeyboardMarkup(kb))
            else:
                await safe_edit(q, "⏳ Building your slip… (the first time can take a minute)")
                legs = slip_legs(await all_picks(), n, mode)
                if len(legs) < 2:
                    await safe_edit(q, "Not enough matches with data in the next 36 hours. Try again later.",
                                    InlineKeyboardMarkup([back_row()]))
                else:
                    total = 1.0
                    lines = [f"🧾 <b>Your {len(legs)}-leg slip</b> "
                             f'({"safest options" if mode == "s" else "best picks"})', ""]
                    for pr, name, p in legs:
                        total *= pr
                        icon = "⚽" if p["sport"] == "football" else "🏀"
                        lines.append(f'{icon} <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
                                     f'   {when(p["utc"])} · ✅ {e(name)} ({pct(pr)})')
                    lines += ["", f"📊 Chance that ALL {len(legs)} win: <b>{pct(total)}</b>",
                              f"💰 Fair odds for this slip: about {1 / total:.2f}. If your bookmaker pays "
                              "less than that, the slip is bad value.",
                              "Even a good slip loses often. One cut leg kills it, so keep the stake small.",
                              "", DISCLAIMER]
                    await asyncio.to_thread(log_preds, [p for _, _, p in legs])
                    other = "b" if mode == "s" else "s"
                    kb = [[Btn(f"{k} legs", callback_data=f"sl:{k}:{mode}") for k in (2, 3, 4, 5)],
                          [Btn("✅ Best picks instead" if mode == "s" else "🛡 Safest options instead",
                               callback_data=f"sl:{n}:{other}")],
                          back_row()]
                    await safe_edit(q, "\n".join(lines), InlineKeyboardMarkup(kb))
        elif d.startswith("cf:"):
            _, t, page = d.split(":")
            t = t if t in TIERS else "h"
            await safe_edit(q, "⏳ Loading picks… (the first time can take a minute)")
            name, lo, hi = TIERS[t]
            items = [p for p in await all_picks() if lo <= p["pick_p"] < hi]
            items.sort(key=lambda p: p["pick_p"], reverse=True)
            chunk, page, pages = paged(items, int(page), 8)
            lines = [f"🎯 <b>{name} confidence picks</b> · next 36h", ""]
            if not items:
                lines.append("No matches in this group right now.")
            for p in chunk:
                icon = "⚽" if p["sport"] == "football" else "🏀"
                lines.append(f'{icon} <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
                             f'   {when(p["utc"])} · ✅ {e(p["pick"])} ({pct(p["pick_p"])})')
            if pages > 1:
                lines.append(f"\nPage {page + 1}/{pages}")
            lines += ["", DISCLAIMER]
            kb = [[Btn(("• " if k == t else "") + v[0], callback_data=f"cf:{k}:0") for k, v in TIERS.items()]]
            nav = []
            if page > 0:
                nav.append(Btn("⬅️ Prev", callback_data=f"cf:{t}:{page - 1}"))
            if page < pages - 1:
                nav.append(Btn("Next ➡️", callback_data=f"cf:{t}:{page + 1}"))
            if nav:
                kb.append(nav)
            await safe_edit(q, "\n".join(lines), InlineKeyboardMarkup(kb + [back_row()]))
        elif d.startswith("vo:"):
            mk = d[3:] if d[3:] in VOLATILE else "X"
            await safe_edit(q, "⏳ Crunching all matches… (the first time can take a minute)")
            rows = await volatile_rows(24)
            rows.sort(key=lambda p: p[VOLATILE[mk][2]], reverse=True)
            lvl = VOLATILE[mk][3]
            lines = [f"🎲 <b>{VOLATILE[mk][1]}</b> · football, next 24h", ""]
            if not rows:
                lines.append("No football matches in the next 24 hours (or data is still loading).")
            for p in rows[:12]:
                v = p[VOLATILE[mk][2]]
                star = "⭐" if v >= lvl else "▫️"
                lines.append(f'{star} {pct(v)} · <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
                             f'      {e(p["league"])} · {when(p["utc"])}')
            lines += ["", f"⭐ = above {round(lvl * 100)}%, the level where this market is worth a look.",
                      "These markets pay well because they miss often. Even the top ones lose more "
                      "than they win, so keep stakes small.", "", DISCLAIMER]
            kb = [[Btn(("✅ " if c == mk else "") + v[0], callback_data=f"vo:{c}")] for c, v in VOLATILE.items()]
            await safe_edit(q, "\n".join(lines), InlineKeyboardMarkup(kb + [back_row()]))
        elif d == "sp:fb":
            rows = [[Btn("📅 All matches, next 24h", callback_data="fa:0")]]
            rows += [[Btn(n, callback_data=f"lg:{c}:0")] for c, n in LEAGUE_NAMES.items()]
            await safe_edit(q, "Pick a league:", InlineKeyboardMarkup(rows + [back_row()]))
        elif d.startswith("fa:"):
            await safe_edit(q, "⏳ Loading matches… (the first time can take a minute)")
            items = await football_next_hours(24)
            kb, page, pages = list_view(items, int(d[3:]), "fa", "sp:fb", lambda it, pg: fb_btn(it, f"a{pg}"))
            text = "📅 <b>Football, next 24 hours</b>" if items else "No football matches in the next 24 hours."
            if pages > 1:
                text += f" (page {page + 1}/{pages})"
            await safe_edit(q, text, kb)
        elif d.startswith("lg:"):
            _, code, page = d.split(":")
            await safe_edit(q, "⏳ Loading matches… (the first time can take a minute)")
            _, up = await football_data(code)
            kb, page, pages = list_view([(code, m) for m in up], int(page), f"lg:{code}", "sp:fb",
                                        lambda it, pg: fb_btn(it, f"l{pg}"))
            text = f"{e(LEAGUE_NAMES[code])}: upcoming matches" if up else \
                f"No upcoming {e(LEAGUE_NAMES[code])} matches in the next few days."
            if pages > 1:
                text += f" (page {page + 1}/{pages})"
            await safe_edit(q, text, kb)
        elif d.startswith("fx:"):
            parts = d.split(":")
            code, mid = parts[1], parts[2]
            src = parts[3] if len(parts) > 3 else "l0"  # where the user came from (old buttons have none)
            await safe_edit(q, "⏳ Crunching the numbers…")
            p = await football_pred(code, mid)
            back_cb = f"fa:{src[1:]}" if src.startswith("a") else f"lg:{code}:{src[1:]}"
            back = InlineKeyboardMarkup([back_row(back_cb)])
            if not p:
                await safe_edit(q, "No prediction available for this match (not enough data, or it has "
                                   "already started).", back)
            else:
                await asyncio.to_thread(log_preds, [p])
                await safe_edit(q, await card(p), back)
        elif d in ("sp:bb", "sp:nba"):
            rows = [[Btn("📅 All games, next 24h", callback_data="ba:0")]]
            rows += [[Btn(v[1], callback_data=f"bl:{c}:0")] for c, v in ESPN_BB.items()]
            await safe_edit(q, "Pick a competition:", InlineKeyboardMarkup(rows + [back_row()]))
        elif d.startswith("ba:"):
            await safe_edit(q, "⏳ Loading games… (the first time can take a minute)")
            items = await bb_all_next_hours(24)
            kb, page, pages = list_view(items, int(d[3:]), "ba", "sp:bb", lambda it, pg: bb_btn(it, pg, "a"))
            text = "📅 <b>Basketball, next 24 hours</b>" if items else "No basketball games in the next 24 hours."
            if pages > 1:
                text += f" (page {page + 1}/{pages})"
            await safe_edit(q, text, kb)
        elif d.startswith("bl:"):
            _, code, page = d.split(":")
            await safe_edit(q, "⏳ Loading games… (the first time can take a minute)")
            items = await bb_next_hours(code, BB_LIST_HOURS)
            kb, page, pages = list_view(items, int(page), f"bl:{code}", "sp:bb",
                                        lambda it, pg: bb_btn(it, pg, "l"))
            text = f"{e(ESPN_BB[code][1])}: games in the next 2 days" if items else \
                f"No {e(ESPN_BB[code][1])} games in the next 2 days."
            if pages > 1:
                text += f" (page {page + 1}/{pages})"
            await safe_edit(q, text, kb)
        elif d.startswith("nb:"):
            parts = d.split(":")
            code, gid = ("NBA", parts[1]) if len(parts) == 2 else (parts[1], parts[2])  # old buttons
            src = parts[3] if len(parts) > 3 else "l0"
            if src[0] not in "al":  # buttons from the previous version only had a page number
                src = "l" + src
            await safe_edit(q, "⏳ Crunching the numbers…")
            p = await bb_pred(code, gid)
            back_cb = f"ba:{src[1:]}" if src.startswith("a") else f"bl:{code}:{src[1:]}"
            back = InlineKeyboardMarkup([back_row(back_cb)])
            if not p:
                await safe_edit(q, "No prediction available for this game (not enough data, or it has "
                                   "already started).", back)
            else:
                await asyncio.to_thread(log_preds, [p])
                await safe_edit(q, await card(p), back)
    except Exception as ex:
        log.exception("button failed: %s", ex)
        await safe_edit(q, "😕 Something went wrong fetching data. Please try again in a minute.",
                        InlineKeyboardMarkup([back_row()]))


# ───────────────────────── ACCURACY TRACKER ─────────────────────────
async def fetch_result(key):
    """Returns (home_score, away_score) if the match is finished, else None."""
    parts = key.split(":")
    kind = parts[0]
    if kind == "fb":
        data = await fd_get(f"/matches/{parts[2]}")
        if data.get("status") != "FINISHED":
            return None
        ft = data["score"]["fullTime"]
        if ft["home"] is None or ft["away"] is None:
            return None
        return ft["home"], ft["away"]
    if kind == "fe":
        path, ev = f"soccer/{ESPN_FB[parts[1]][0]}", parts[2]
    elif kind == "bb":
        path, ev = ESPN_BB[parts[1]][0], parts[2]
    elif kind == "nba":  # picks saved by the first version of the bot
        path, ev = "basketball/nba", parts[1]
    else:
        return None
    async with httpx.AsyncClient(timeout=25) as c:
        r = await c.get(f"{ESPN_BASE}/{path}/summary", params={"event": ev})
    r.raise_for_status()
    comp = r.json()["header"]["competitions"][0]
    if not comp["status"]["type"]["completed"]:
        return None
    sc = {t["homeAway"]: int(float(t["score"])) for t in comp["competitors"]}
    return sc["home"], sc["away"]


def _pending(cutoff, limit):
    return run("SELECT key, home, away, pick, market FROM preds WHERE correct IS NULL "
               "AND home IS NOT NULL AND kickoff < ? ORDER BY kickoff LIMIT ?",
               (cutoff, limit), "all")


def _save_result(key, outcome, correct):
    run("UPDATE preds SET outcome=?, correct=? WHERE key=?", (outcome, correct, key))


async def settle(limit=20):
    """Check finished matches and mark logged picks right or wrong."""
    cutoff = (datetime.now(timezone.utc) - timedelta(hours=3)).isoformat()
    rows = await asyncio.to_thread(_pending, cutoff, limit)
    results = {}
    for key, home, away, pick, market in rows:
        base = key.split(":safe")[0]
        if base not in results:
            try:
                results[base] = await fetch_result(base)
            except Exception as ex:
                log.warning("settle %s failed: %s", base, ex)
                results[base] = None
        res = results[base]
        if not res:
            continue
        hs, as_ = res
        if market is None:  # picks saved by the first version were result picks
            market = "H" if pick == f"{home} win" else "A" if pick == f"{away} win" else "X"
        try:
            ok = int(eval_market(market, hs, as_))
        except KeyError:
            continue
        await asyncio.to_thread(_save_result, key, f"{hs}-{as_}", ok)


def record_text():
    rows = run("SELECT key, sport, prob, correct, kickoff FROM preds WHERE correct IS NOT NULL", fetch="all")
    pending = run("SELECT COUNT(*) FROM preds WHERE correct IS NULL", fetch="one")[0]
    if not rows:
        return ("📈 <b>Track record</b>\n\nNo finished picks yet. Results are checked automatically "
                f"after matches end. ({pending} picks waiting.)")

    def line(label, subset):
        if not subset:
            return None
        hit = sum(r[3] for r in subset)
        avg = sum(r[2] for r in subset) / len(subset)
        return f"{label}: <b>{hit}/{len(subset)}</b> ({hit / len(subset) * 100:.0f}%) · model expected {avg * 100:.0f}%"

    best = [r for r in rows if not r[0].endswith(":safe")]
    safe = [r for r in rows if r[0].endswith(":safe")]
    month_ago = (datetime.now(timezone.utc) - timedelta(days=30)).isoformat()
    parts = [
        line("Best picks", best),
        line("⚽ Football", [r for r in best if r[1] == "football"]),
        line("🏀 Basketball", [r for r in best if r[1] in ("basketball", "nba")]),
        line("💪 High confidence (65%+)", [r for r in best if r[2] >= HIGH_CONF]),
        line("👍 Medium (55-65%)", [r for r in best if 0.55 <= r[2] < HIGH_CONF]),
        line("⚠️ Low (under 55%)", [r for r in best if r[2] < 0.55]),
        line("🛡 Safer options", safe),
        line("🗓 Last 30 days", [r for r in best if r[4] >= month_ago]),
    ]
    body = "\n".join(x for x in parts if x)
    return (f"📈 <b>Track record</b>\n\n{body}\n\n"
            f"⏳ {pending} picks still waiting for results (matches not played yet, or being checked).\n"
            "Every pick the bot shows you is saved here, once per match. Tap a button below to see them.\n"
            "\"Model expected\" is the average confidence. If it matches the real %, the model is well calibrated.\n\n"
            + DISCLAIMER)


PICKS_PER_PAGE = 10
HIGH_CONF = 0.65
# list kinds: (title, settled?, filter on (key, prob))
PICK_LISTS = {
    "d": ("✅❌ <b>Best picks, settled</b> (newest first)", True, lambda k, p: not k.endswith(":safe")),
    "h": ("💪 <b>High confidence picks, settled</b> (65%+, newest first)", True,
          lambda k, p: not k.endswith(":safe") and p >= HIGH_CONF),
    "s": ("🛡 <b>Safer options, settled</b> (newest first)", True, lambda k, p: k.endswith(":safe")),
    "w": ("⏳ <b>Waiting picks</b> (soonest first)", False, lambda k, p: True),
}
PICK_BUTTONS = {"d": "✅❌ Best picks", "h": "💪 High confidence", "s": "🛡 Safer options", "w": "⏳ Waiting"}


def record_kb(back=True):
    rows = [[Btn(PICK_BUTTONS["d"], callback_data="pk:d:0"), Btn(PICK_BUTTONS["h"], callback_data="pk:h:0")],
            [Btn(PICK_BUTTONS["s"], callback_data="pk:s:0"), Btn(PICK_BUTTONS["w"], callback_data="pk:w:0")]]
    return InlineKeyboardMarkup(rows + ([back_row()] if back else []))


def picks_page(kind, page):
    """A page of logged picks, filtered by kind (see PICK_LISTS)."""
    title, settled, keep = PICK_LISTS.get(kind, PICK_LISTS["d"])
    where = "correct IS NOT NULL" if settled else "correct IS NULL"
    rows = run(f"SELECT key, match, pick, prob, correct, outcome, kickoff FROM preds WHERE {where}", fetch="all")
    rows = sorted([r for r in rows if keep(r[0], r[3])], key=lambda r: r[6], reverse=settled)
    total = len(rows)
    pages = max(1, math.ceil(total / PICKS_PER_PAGE))
    page = min(max(page, 0), pages - 1)
    now = datetime.now(timezone.utc)
    lines = [f"{title}\nTotal: {total} · page {page + 1}/{pages}\n"]
    if settled and total:
        won = sum(r[4] for r in rows)
        lines[0] += f"Won {won}, lost {total - won} ({won / total * 100:.0f}%)\n"
    for key, match, pick, prob, correct, outcome, kickoff in rows[page * PICKS_PER_PAGE:(page + 1) * PICKS_PER_PAGE]:
        ko = datetime.fromisoformat(kickoff)
        day = ko.astimezone(TZ).strftime("%d %b %H:%M")
        safe = "🛡 " if key.endswith(":safe") else ""
        if settled:
            lines.append(f'{"✅" if correct else "❌"} <b>{e(match)}</b>\n'
                         f'   {e(pick)} ({pct(prob)}) · final score {e(outcome)} · {day}')
        else:
            icon = "🔄" if ko < now - timedelta(hours=3) else "⏳"  # 🔄 = played, result not checked yet
            lines.append(f"{icon} {safe}<b>{e(match)}</b>\n   {e(pick)} ({pct(prob)}) · {day}")
    if not total:
        lines.append("Nothing here yet.")
    if not settled:
        lines.append("\n🛡 = safer option. ⏳ = not played yet. 🔄 = played, result being checked.")
    nav = []
    if page > 0:
        nav.append(Btn("⬅️ Prev", callback_data=f"pk:{kind}:{page - 1}"))
    if page < pages - 1:
        nav.append(Btn("Next ➡️", callback_data=f"pk:{kind}:{page + 1}"))
    others = [Btn(PICK_BUTTONS[k], callback_data=f"pk:{k}:0") for k in PICK_LISTS if k != kind]
    kb = ([nav] if nav else []) + [others[:2], others[2:], back_row("rec")]
    return "\n".join(lines), InlineKeyboardMarkup(kb)


async def cmd_record(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(await asyncio.to_thread(record_text), parse_mode=ParseMode.HTML,
                                    reply_markup=record_kb(back=False))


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
        async def warm_fd():
            for code in FD_LEAGUES:
                try:
                    await football_data(code)
                except Exception as ex:
                    log.warning("warm %s failed: %s", code, ex)

        async def warm_espn():
            for code in ESPN_FB:
                try:
                    await football_data(code)
                except Exception as ex:
                    log.warning("warm %s failed: %s", code, ex)
            for code in ESPN_BB:
                try:
                    await bb_data(code)
                except Exception as ex:
                    log.warning("warm %s failed: %s", code, ex)

        await asyncio.gather(warm_fd(), warm_espn())
        if time.time() - _last_settle > 2 * 3600:
            _last_settle = time.time()
            await settle()
    finally:
        _tick_busy = False


async def daily_broadcast(bot, force=False):
    today = datetime.now(TZ).date().isoformat()
    if not force and await asyncio.to_thread(meta_get, "last_daily") == today:
        return  # already sent today (protects against double cron calls)
    text = "☀️ <b>Good morning!</b>\n\n" + await picks_text()  # if this fails, today is not marked as sent
    await asyncio.to_thread(meta_set, "last_daily", today)
    for chat_id in await asyncio.to_thread(sub_all):
        try:
            await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)
        except Exception as ex:
            log.warning("send to %s failed: %s", chat_id, ex)
        await asyncio.sleep(0.05)
    if CHANNEL_ID:  # also post to your public channel (the bot must be an admin there)
        try:
            link = f"\n\n🤖 Full analysis in the bot: https://t.me/{bot.username}" if bot.username else ""
            await bot.send_message(CHANNEL_ID, text + link, parse_mode=ParseMode.HTML,
                                   disable_web_page_preview=True)
            if datetime.now(TZ).weekday() == 0:  # Mondays: also post the running track record
                await bot.send_message(CHANNEL_ID, await asyncio.to_thread(record_text),
                                       parse_mode=ParseMode.HTML)
        except Exception as ex:
            log.warning("channel post failed: %s", ex)


async def job_tick(ctx: ContextTypes.DEFAULT_TYPE):
    await tick()


async def job_daily(ctx: ContextTypes.DEFAULT_TYPE):
    await daily_broadcast(ctx.bot)


# ───────────────────────── APP SETUP ─────────────────────────
# ───────────────────────── SCREENSHOT SCANNER ─────────────────────────
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "")
GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-flash-latest")
GEMINI_FALLBACK = os.getenv("GEMINI_FALLBACK", "gemini-flash-lite-latest")  # used when the main model is busy
SCAN = {}  # chat_id -> {"items": [...], "pending": 0, "added": 0, "failed": 0, "rated": None}
SCAN_MAX = 150
_gem_sem = asyncio.Semaphore(2)

SCAN_PROMPT = (
    "This is a screenshot from a betting app that lists football or basketball matches. "
    "Return ONLY a JSON array with one object per match: "
    '{"home": "...", "away": "...", "market": "...", "scope": "...", "team": "...", "pick_text": "..."}. '
    "home = first/top team, away = second/bottom team. Copy team names as shown (if cut off with dots, "
    "drop the dots). 'market' = the option that is already selected / highlighted / ticked for that match, "
    "or null if the screenshot shows no selected option. Use ONLY these codes: "
    "1 (home win), X (draw), 2 (away win), 1X, X2, 12, O1.5, O2.5, O3.5, U1.5, U2.5, U3.5, "
    "GG (both teams score), NG (not both teams score), 1H_X (1st half draw), 1H_GG (both score in 1st half). "
    "For basketball totals use O or U plus the line, like O165.5. For any Over/Under pick also fill 'scope': "
    '"full" (whole game total, incl. OT), "1H" (first half), "2H" (second half) or "team" (points of ONE team; '
    "then 'team' = that team's name as shown). Read the bet title carefully, e.g. '1st Half - Over/Under', "
    "'Stetson Hatters Over/Under' means team points. Otherwise scope and team are null. If a pick is shown that fits none of "
    'these, use "OTHER". pick_text = the pick as written in the screenshot, or null. '
    "Ignore odds, ads and headers. If there are no matches, return []."
)


async def gemini_read(data, mime):
    body = {"contents": [{"parts": [{"text": SCAN_PROMPT},
                                    {"inline_data": {"mime_type": mime,
                                                     "data": base64.b64encode(data).decode()}}]}],
            "generationConfig": {"responseMimeType": "application/json", "temperature": 0}}
    models = [GEMINI_MODEL, GEMINI_MODEL, GEMINI_FALLBACK, GEMINI_FALLBACK, GEMINI_MODEL]
    async with _gem_sem:
        for attempt, model in enumerate(models):
            url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
            try:
                async with httpx.AsyncClient(timeout=90) as c:
                    r = await c.post(url, json=body, headers={"x-goog-api-key": GEMINI_API_KEY})
            except httpx.HTTPError as ex:
                log.warning("gemini network error: %s", ex)
                r = None
            if r is not None and r.status_code not in (429, 500, 502, 503, 504):
                break
            log.warning("gemini %s busy (%s), attempt %s", model, r.status_code if r is not None else "net", attempt + 1)
            if attempt < len(models) - 1:
                await asyncio.sleep(4 + 4 * attempt)
    if r is None:
        raise RuntimeError("Google could not be reached")
    if r.status_code != 200:
        raise RuntimeError(f"Gemini error {r.status_code}"
                           + (" (Google is busy, try again in a minute)" if r.status_code in (429, 500, 502, 503, 504) else f": {r.text[:100]}"))
    text = r.json()["candidates"][0]["content"]["parts"][0]["text"].strip()
    text = re.sub(r"^```(?:json)?|```$", "", text, flags=re.M).strip()
    arr = json.loads(text)
    if isinstance(arr, dict):
        arr = next((v for v in arr.values() if isinstance(v, list)), [])
    out = []
    for it in arr:
        if isinstance(it, dict) and it.get("home") and it.get("away"):
            mk = str(it.get("market") or "").upper().replace(" ", "").replace("OVER", "O").replace("UNDER", "U")
            out.append({"home": str(it["home"]).strip(" .…"), "away": str(it["away"]).strip(" .…"),
                        "market": mk or None, "pick_text": it.get("pick_text"),
                        "scope": str(it.get("scope") or "full").lower().replace("1h", "1H").replace("2h", "2H"),
                        "team": it.get("team")})
    return out


_STOP = {"fc", "cf", "sc", "afc", "club", "the", "bk", "bc", "kk", "ac", "as", "cd", "ud", "sv", "fk", "sk",
         "de", "la", "el", "al", "ssc", "us", "vfl", "vfb", "tsg", "fsv", "1", "u21", "women"}


_ALIAS = {"man": "manchester", "utd": "united", "st": "saint", "int": "inter", "atl": "atletico"}


def _norm(s):
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode().lower().replace("&", " and ")
    toks = [_ALIAS.get(t, t) for t in re.sub(r"[^a-z0-9 ]", " ", s).split() if t not in _STOP]
    return " ".join(toks)


def _sim(a, b):
    na, nb = _norm(a), _norm(b)
    if not na or not nb:
        return 0.0
    if len(na) >= 3 and (nb.startswith(na) or na.startswith(nb)):
        return 0.95
    ta, tb = set(na.split()), set(nb.split())
    if ta <= tb or tb <= ta:
        return 0.9
    return difflib.SequenceMatcher(None, na, nb).ratio()


def find_fixture(pool, home, away):
    """pool: list of (sport, code, match). Returns (entry, swapped) or None."""
    best = None
    for ent in pool:
        m = ent[2]
        for swapped in (False, True):
            h, a = (m["away"], m["home"]) if swapped else (m["home"], m["away"])
            sh, sa = _sim(home, h), _sim(away, a)
            if min(sh, sa) >= 0.62 and (sh + sa) / 2 >= 0.72:
                sc = (sh + sa) / 2 - (0.01 if swapped else 0)
                if not best or sc > best[0]:
                    best = (sc, ent, swapped)
    return (best[1], best[2]) if best else None


def market_prob(p, mk, scope="full", team=None):
    h, a = p["home"], p["away"]
    if p["sport"] == "football":
        m = {"1": (f"{h} win", p["p_home"]), "X": ("Draw", p["p_draw"]), "2": (f"{a} win", p["p_away"]),
             "1X": (f"{h} or draw", p["p_home"] + p["p_draw"]), "X2": (f"Draw or {a}", p["p_draw"] + p["p_away"]),
             "12": ("No draw", 1 - p["p_draw"]),
             "O1.5": ("Over 1.5 goals", p["over15"]), "U1.5": ("Under 1.5 goals", 1 - p["over15"]),
             "O2.5": ("Over 2.5 goals", p["over25"]), "U2.5": ("Under 2.5 goals", 1 - p["over25"]),
             "O3.5": ("Over 3.5 goals", p["over35"]), "U3.5": ("Under 3.5 goals", 1 - p["over35"]),
             "GG": ("Both teams score", p["btts"]), "NG": ("Not both teams score", 1 - p["btts"]),
             "1H_X": ("1st half draw", p["h1_draw"]), "1H_GG": ("GG in 1st half", p["h1_btts"])}
        return m.get(mk)
    if mk == "1":
        return (f"{h} win", p["p_home"])
    if mk == "2":
        return (f"{a} win", p["p_away"])
    mt = re.fullmatch(r"([OU])(\d+(?:\.\d+)?)", mk or "")
    if mt and p.get("total"):
        sd = ESPN_BB[p["key"].split(":")[1]][2]["sd"]
        line = float(mt.group(2))
        if scope == "1H":
            mean, sd, tag = 0.49 * p["total"], sd * 0.72, " (1st half)"
        elif scope == "2H":
            mean, sd, tag = 0.51 * p["total"], sd * 0.72, " (2nd half)"
        elif scope == "team":
            if not team or "team_h" not in p:
                return None
            is_home = _sim(team, h) >= _sim(team, a)
            mean, sd, tag = (p["team_h"] if is_home else p["team_a"]), sd * 0.72, f" ({h if is_home else a})"
        else:
            mean, tag = p["total"], ""
        if abs(line - mean) > 3.2 * sd:  # line does not fit this kind of bet, so don't guess
            return None
        over = 1 - _ncdf((line - mean) / sd)
        return (f"Over {line:g} points{tag}", over) if mt.group(1) == "O" else (f"Under {line:g} points{tag}", 1 - over)
    return None


_SWAP = {"1": "2", "2": "1", "1X": "X2", "X2": "1X"}


async def scan_pool():
    async def load():
        pool = []
        for code, m in await football_next_hours(96):
            pool.append(("football", code, m))
        for code in ESPN_BB:
            try:
                pool += [("basketball", c, g) for c, g in await bb_next_hours(code, 96)]
            except Exception as ex:
                log.warning("scan pool %s failed: %s", code, ex)
        return pool
    return await cached("scanpool", 300, load)


async def scan_rate(items):
    pool = await scan_pool()
    rated, nomatch, norate = [], [], []
    for it in items:
        found = find_fixture(pool, it["home"], it["away"])
        name = f'{it["home"]} vs {it["away"]}'
        if not found:
            nomatch.append(name)
            continue
        (sport, code, m), swapped = found
        try:
            p = await (football_pred(code, m["id"]) if sport == "football" else bb_pred(code, m["id"]))
        except Exception as ex:
            log.warning("scan pred failed: %s", ex)
            p = None
        if not p:
            norate.append(f"{name} (not enough data)")
            continue
        mk = it["market"]
        if mk and mk != "OTHER":
            if swapped:
                mk = _SWAP.get(mk, mk)
            res = market_prob(p, mk, it.get("scope") or "full", it.get("team"))
            if res and p["sport"] == "football" and re.fullmatch(r"[OU]\d.*", mk) and (it.get("scope") or "full") != "full":
                res = None
            if not res:
                norate.append(f'{name} ({it.get("pick_text") or mk}: this option can\'t be rated)')
                continue
            label, prob, who = res[0], res[1], "you"
        elif mk == "OTHER":
            norate.append(f'{name} ({it.get("pick_text") or "this option"} can\'t be rated)')
            continue
        else:
            label, prob, who = p["pick"], p["pick_p"], "bot"
        rated.append({"p": p, "label": label, "prob": prob, "who": who})
    rated.sort(key=lambda r: r["prob"], reverse=True)
    return rated, nomatch, norate


def scan_text(rated, nomatch, norate, n):
    show = rated[:n] if n else rated
    title = f"🏆 <b>Top {len(show)} of {len(rated)}</b>" if n and len(rated) > n else f"🏆 <b>All {len(rated)}, best first</b>"
    lines = [title, "🧑 = the option you picked · 🤖 = the bot's own pick", ""]
    for i, r in enumerate(show, 1):
        p = r["p"]
        icon = "⚽" if p["sport"] == "football" else "🏀"
        warn = " ⚠️" if p.get("limited") else ""
        lines.append(f'{i}. {icon} <b>{e(p["home"])} vs {e(p["away"])}</b>\n'
                     f'    {"🧑" if r["who"] == "you" else "🤖"} {e(r["label"])} ({pct(r["prob"])}){warn}')
    if n and len(rated) > n:
        lines += ["", f"Dropped {len(rated) - n} weaker options."]
    if norate:
        lines += ["", "🤷 <b>Can't rate:</b>"] + [f"• {e(x)}" for x in norate[:15]]
    if nomatch:
        lines += ["", "❓ <b>No data for these (league not covered or no upcoming match found):</b>"] + \
                 [f"• {e(x)}" for x in nomatch[:20]]
    lines += ["", "⚠️ = little data on a team. Chance of ALL winning is much lower than each one, so keep slips short.",
              DISCLAIMER]
    return "\n".join(lines)


def scan_kb():
    return InlineKeyboardMarkup([
        [Btn("🏆 Top 5", callback_data="sc:5"), Btn("Top 10", callback_data="sc:10"), Btn("Top 15", callback_data="sc:15")],
        [Btn("Top 20", callback_data="sc:20"), Btn("Top 30", callback_data="sc:30"), Btn("All ranked", callback_data="sc:0")],
        [Btn("🧹 Clear and start over", callback_data="sc:clear")], back_row()])


async def send_long(bot, chat_id, text, markup=None):
    chunks, cur = [], ""
    for line in text.split("\n"):
        if len(cur) + len(line) + 1 > 3800:
            chunks.append(cur)
            cur = ""
        cur += line + "\n"
    chunks.append(cur)
    for i, c in enumerate(chunks):
        await bot.send_message(chat_id, c.strip(), parse_mode=ParseMode.HTML, disable_web_page_preview=True,
                               reply_markup=markup if i == len(chunks) - 1 else None)


SCAN_HELP = ("📷 <b>Scan screenshots</b>\n\n"
             "Send me screenshots from your bookmaker (as photos, or as files for sharper text). You can send many.\n\n"
             "• <b>No picks selected</b> → I give my best pick for each match.\n"
             "• <b>Picks already selected</b> → I rate each one and rank them, so you can keep only the best 5, 10, 15, 20 or 30.\n\n"
             "I only know the leagues in this bot (big football leagues, Europa, NBA, NCAA). Other leagues show as "
             "'no data'. Odd options I don't model show as 'can't rate'.\n\n"
             "After sending, tap a Top button. Always check that the match I read is the right one.")


async def on_photo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    chat = msg.chat_id
    if not GEMINI_API_KEY:
        await msg.reply_text("📷 Screenshot reading isn't switched on yet (the owner needs to add GEMINI_API_KEY).")
        return
    st = SCAN.setdefault(chat, {"items": [], "pending": 0, "added": 0, "failed": 0, "rated": None, "err": ""})
    st["pending"] += 1
    log.info("scan: picture received from chat %s", chat)
    if st["pending"] == 1:
        try:
            await msg.reply_text("📷 Got it, reading your screenshot(s)… this can take up to a minute.")
        except Exception as ex:
            log.warning("scan ack failed: %s", ex)
    try:
        if msg.photo:
            f, mime = await ctx.bot.get_file(msg.photo[-1].file_id), "image/jpeg"
        else:
            f, mime = await ctx.bot.get_file(msg.document.file_id), msg.document.mime_type or "image/jpeg"
        data = bytes(await f.download_as_bytearray())
        for it in await gemini_read(data, mime):
            key = (_norm(it["home"]), _norm(it["away"]), it["market"])
            if len(st["items"]) < SCAN_MAX and key not in {(_norm(x["home"]), _norm(x["away"]), x["market"]) for x in st["items"]}:
                st["items"].append(it)
                st["added"] += 1
        st["rated"] = None
    except Exception as ex:
        log.warning("scan failed: %s", ex)
        st["failed"] += 1
        st["err"] = str(ex)[:150]
    finally:
        st["pending"] -= 1
    if st["pending"] > 0:
        return
    text = f"📷 Read <b>{st['added']}</b> new match(es). Total so far: <b>{len(st['items'])}</b>."
    if st["failed"]:
        text += f"\n⚠️ {st['failed']} picture(s) failed to read ({e(st['err'])}). Try again in a minute."
    if st["added"] == 0 and not st["failed"]:
        text += "\nI couldn't find matches in that picture. Try a clearer screenshot."
    text += "\n\nSend more, or choose how many to keep:"
    st["added"] = st["failed"] = 0
    await msg.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=scan_kb())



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
    app.add_handler(CommandHandler("stats", cmd_stats))
    app.add_handler(CommandHandler("myid", cmd_myid))
    app.add_handler(MessageHandler(filters.PHOTO | filters.Document.IMAGE, on_photo))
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
        task = request.path_params["task"]
        if task == "tick":
            coro = tick(ptb.bot)
        elif task == "daily":  # add &force=1 to the link to send again even if already sent today
            coro = daily_broadcast(ptb.bot, force=bool(request.query_params.get("force")))
        else:
            return Response(status_code=404)
        t = asyncio.create_task(coro)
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
