"""RSI(14) crossing its 20 EMA/SMA on 15-min candles, all F&O stocks. Entry gates: the Entry recipes that are ON now.
Exit: 15-min trail, else last candle of the day. Results are % on the STOCK price (no option premium, no costs). Read-only."""
import csv, json, threading, time, urllib.parse
from datetime import datetime, timedelta
from flask import jsonify, render_template, request

m = None                     # the main module, set by register()
job = {"state": "idle", "done": 0, "total": 0, "failed": 0, "error": None, "result": None}
lock = threading.Lock()
# conditions that can be rebuilt from stock candles; every other ON tick is reported as not applied
CAN = ("vol_strong", "ratio", "share", "pressure", "dv0930", "dv1030", "dvavg", "brk1", "brk2", "brk3")


def bars15(day):
    """5-min candles of one day -> completed 15-min candles [start_minute, high, low, close]."""
    out = {}
    for c in day:
        mins = int(c[0][11:13]) * 60 + int(c[0][14:16])
        k = 555 + (mins - 555) // 15 * 15
        b = out.setdefault(k, [k, c[2], c[3], c[4]])
        b[1], b[2], b[3] = max(b[1], c[2]), min(b[2], c[3]), c[4]
    return [out[k] for k in sorted(out)]


def average_line(vals, n, kind):
    out, prev = [None] * len(vals), None
    for i in range(n - 1, len(vals)):
        win = vals[i - n + 1:i + 1]
        if None in win:
            continue
        prev = sum(win) / n if (kind == "SMA" or prev is None) else prev + 2 / (n + 1) * (vals[i] - prev)
        out[i] = prev
    return out


def exit_trade(bars, i, side):
    """Exit (price, minute, reason) after entering at the close of bars[i]."""
    for j in range(i + 1, len(bars)):
        cur, prev = bars[j], bars[j - 1]
        hit = cur[3] < prev[2] if side == "Buy" else cur[3] > prev[1]
        if hit and cur[0] - prev[0] == 15:
            return cur[3], cur[0] + 15, "15-min trail"
    return bars[-1][3], min(bars[-1][0] + 15, 915), "day end"


def recipe_fails(sym, side, t, price, date, days, order, daily, on, cfg):
    """Names of the ON conditions that block this entry. t = entry minute of the day."""
    if not on:
        return []
    hm = lambda c: int(c[0][11:13]) * 60 + int(c[0][14:16])
    today = [c for c in days[date] if hm(c) + 5 <= t]
    base = [{c[0][11:16]: c for c in days[d]} for d in order[max(0, order.index(date) - 10):order.index(date)]]
    enough, col = m._VOL_MIN_HISTORY_SESSIONS, 0 if side == "Buy" else 1
    press = lambda c: m._directional_pressure(c[2], c[3], c[4], c[5])
    mean = lambda xs: sum(xs) / len(xs) if len(xs) >= enough else 0
    first = next((c for c in today if hm(c) == 555), None)
    firsts = [s["09:15"] for s in base if "09:15" in s]

    def vol_ratio(c):
        avg = mean([press(s[c[0][11:16]])[col] for s in base if c[0][11:16] in s])
        return press(c)[col] / avg if avg else None

    def value(k):
        if k == "vol_strong":
            if not today:
                return None
            r = vol_ratio(today[-1])
            label = m._volume_strength_label(r, vol_ratio(today[-2]) if len(today) > 1 else None)
            return None if label is None else label == "Strong"
        if k in ("ratio", "share", "pressure"):
            if not first or len(firsts) < enough:
                return None
            if k == "share":
                return press(first)[col] / first[5] * 100 if first[5] else None
            avg = mean([c[5] if k == "ratio" else press(c)[col] for c in firsts])
            return (first[5] if k == "ratio" else press(first)[col]) / avg if avg else None
        if k in ("dv0930", "dv1030", "dvavg"):
            end = {"dv0930": 570, "dv1030": 630, "dvavg": t}[k]
            if t < end + (0 if k == "dvavg" else 2):
                return None
            limit = 9999 if k == "dvavg" else end
            avg = mean([sum(c[5] for c in s.values() if hm(c) + 5 <= limit) for s in base])
            return sum(c[5] for c in today if hm(c) + 5 <= end) / avg if avg else None

    fails = []
    for k in on:
        if k.startswith("brk"):
            continue
        v = value(k)
        if v is None:
            if k == "vol_strong" or cfg["if_missing"] == "skip":
                fails.append(k)
        elif not (v if k == "vol_strong" else v >= cfg[k]["min"]):
            fails.append(k)
    levels = [int(k[3]) for k in on if k.startswith("brk")]
    if levels:
        view = m._daily_brk_view(m._daily_brk_calc(daily, date), side, price)
        if (view is None and cfg["if_missing"] == "skip") or (view and view["level"] not in levels):
            fails.append("breakout")
    return fails


def candles(url, token):
    """_vol_fetch_candles, waiting and retrying when Upstox is busy or rate-limiting."""
    for wait in (5, 15, 45, None):
        try:
            return m._vol_fetch_candles(url, token)
        except Exception as e:
            code = getattr(e, "code", None)
            if wait is None or (code is not None and code != 429 and code < 500):
                raise
            time.sleep(wait)


def fetch(key, unit, start, end, token):
    """Upstox v3 candles, in 28-day chunks (minute data is limited to one month per request)."""
    q, rows, to = urllib.parse.quote(key, safe="|"), [], end
    while to >= start:
        frm = max(start, to - timedelta(days=27 if unit.startswith("minutes") else 3000))
        rows += candles(f"https://api.upstox.com/v3/historical-candle/{q}/{unit}/{to}/{frm}", token)
        time.sleep(0.15)
        to = frm - timedelta(days=1)
    return sorted(rows, key=lambda c: c[0])


FILTERS = {"first": "First cross only", "rsi50": "RSI 50 rule", "vol": "Volume Strong at signal candle",
           "early": "Entry 09:30 to 11:00"}


def filters():
    """RSI Setup's own tick boxes (saved), all ON until changed. No other page reads these."""
    try:
        saved = json.loads(m.get_setting("rsi_filters") or "{}")
    except ValueError:
        saved = {}
    return {k: bool(saved.get(k, True)) for k in FILTERS}


def setup_fails(flt, side, t, rsi, first):
    out = []
    if flt.get("first") and not first:
        out.append("not the first cross")
    if flt.get("rsi50") and not (rsi > 50 if side == "Buy" else rsi < 50):
        out.append("RSI wrong side of 50")
    if flt.get("early") and not 570 <= t <= 660:
        out.append("outside 09:30-11:00")
    return out


def filters_api():
    if request.method == "POST":
        d = request.get_json(silent=True) or {}
        m.set_setting("rsi_filters", json.dumps({k: bool(d.get(k)) for k in FILTERS}))
    return jsonify([{"key": k, "label": v, "on": filters()[k]} for k, v in FILTERS.items()])


def one_stock(sym, key, token, p, on, cfg):
    end, start = p["end"], p["start"]
    days = {}
    raw = fetch(key, "minutes/5", start - timedelta(days=30), end, token)
    if p.get("scan"):
        now = datetime.utcnow() + m.IST_OFFSET
        live = m._vol_fetch_candles("https://api.upstox.com/v3/historical-candle/intraday/"
                                    f"{urllib.parse.quote(key, safe='|')}/minutes/5", token)
        done = [c for c in live if datetime.strptime(c[0][:19], "%Y-%m-%dT%H:%M:%S") + timedelta(minutes=5) <= now]
        raw = list({c[0]: c for c in raw + done}.values())
    for c in raw:
        if int(c[0][11:13]) * 60 + int(c[0][14:16]) < 915:
            days.setdefault(c[0][:10], []).append(c)
    order = sorted(days)
    daily = (fetch(key, "days/1", start - timedelta(days=m.BRK_LOOKBACK_DAYS), end, token)
             if any(k.startswith("brk") for k in on) else [])
    bars = {d: bars15(days[d]) for d in order}
    now = datetime.utcnow() + m.IST_OFFSET
    if p.get("scan") and str(now.date()) in bars:          # drop the still-forming 15-min candle
        bars[str(now.date())] = [x for x in bars[str(now.date())] if x[0] + 15 <= now.hour * 60 + now.minute]
    flat = [(d, i) for d in order for i in range(len(bars[d]))]
    rsi = m.calculate_rsi([bars[d][i][3] for d, i in flat], 14)
    avg = average_line(rsi, 20, p["kind"])
    trades, busy, crossed = [], None, set()
    flt = p.get("flt") or {}
    for n in range(1, len(flat)):
        d, i = flat[n]
        if d < str(start) or None in (rsi[n - 1], avg[n - 1]):
            continue
        before, now = rsi[n - 1] - avg[n - 1], rsi[n] - avg[n]
        side = "Buy" if before <= 0 < now else "Sell" if before >= 0 > now else None
        t = bars[d][i][0] + 15
        hhmm = f"{t // 60:02d}:{t % 60:02d}"
        first = (d, side) not in crossed
        if side:
            crossed.add((d, side))
        if not side or t >= 915 or (p["from"] and hhmm < p["from"]) or (p["to"] and hhmm > p["to"]):
            continue
        if busy and busy[0] == d and t < busy[1]:
            continue                       # this stock still has an open trade
        price = bars[d][i][3]
        fails = recipe_fails(sym, side, t, price, d, days, order, daily, on, cfg)
        fails += setup_fails(flt, side, t, rsi[n], first)
        if flt.get("vol") and "vol_strong" not in on and not fails:
            fails += recipe_fails(sym, side, t, price, d, days, order, daily, ["vol_strong"], cfg)
        out, xt, why = exit_trade(bars[d], i, side)
        pnl = (out - price) / price * 100 * (1 if side == "Buy" else -1)
        ex, best = {}, None
        if not fails and p.get("exits"):
            try:
                ex, best = replay(sym, key, token, d, side, t, price, days, order, p["kind"])
            except Exception as e:
                job["error"] = f"{sym} exit replay: {type(e).__name__} {e}"[:150]
        if not fails and not p.get("scan"):
            busy = (d, xt)
        trades.append({"date": d, "symbol": sym, "side": side, "in": hhmm, "entry": round(price, 2),
                       "out": f"{xt // 60:02d}:{xt % 60:02d}", "exit": round(out, 2), "why": why,
                       "rsi": round(rsi[n], 1), "pnl": round(pnl, 3), "ok": not fails, "ex": ex, "best": best})
    return trades


def replay(sym, key, token, d, side, t, price, days, order, kind="EMA"):
    """One RSI entry through every Exit Compare rule, on STOCK prices. ({rule: % result}, best favourable %)."""
    q = urllib.parse.quote(key, safe="|")
    raw = candles(f"https://api.upstox.com/v3/historical-candle/{q}/minutes/1/{d}/{d}", token)
    time.sleep(0.15)
    spot = [c for c in raw if c[0][11:16] < "15:15"]
    if not spot:
        return {}, None
    # a Sell gains when the stock falls, so it is priced on the mirrored series
    px = spot if side == "Buy" else [[c[0], 2 * price - c[1], 2 * price - c[3], 2 * price - c[2], 2 * price - c[4], *c[5:]] for c in spot]
    i = order.index(d)
    warm = [tuple(c[1:5]) for c in days[order[i - 1]]] if i else []
    entry = datetime.strptime(d, "%Y-%m-%d") + timedelta(minutes=t)
    trade = {"direction": side, "entry_ist": entry, "entry_price": price, "qty": 1, "strike": None,
             "vol_slots": m._volume_slots_from_raw([c for x in order[max(0, i - 10):i] for c in days[x]])}
    params = m._ec_params()
    if (params["eod_h"], params["eod_m"]) > (15, 15):
        params.update(eod_h=15, eod_m=15)
    res = m._ec_replay_trade(trade, spot, warm, px, params)
    best = max([(c[2] - price) / price * 100 for c in px if int(c[0][11:13]) * 60 + int(c[0][14:16]) >= t] or [0])
    out = {k: v["pct"] for k, v in res.items() if v.get("pct") is not None}
    out.update(extra_exits(d, side, t, price, days, order, px, kind))
    return out, max(best, 0)


EXTRA = {"x_rsi": "RSI cross-back over its 20 average", "x_atr2": "ATR trail 2 x ATR14 (15-min close)",
         "x_atr3": "ATR trail 3 x ATR14 (15-min close)",  "x_t60": "Time exit 60 min",
         "x_t120": "Time exit 120 min", "x_sl": "Stock stop 0.5% / target 1%"}


def extra_exits(d, side, t, price, days, order, px, kind):
    """The added exit rules. px = 1-min candles of the day, already mirrored for a Sell. % on the stock price."""
    flat = [(x, b) for x in order for b in bars15(days[x])]
    i = next((n for n, (x, b) in enumerate(flat) if x == d and b[0] + 15 == t), None)
    mins = lambda c: int(c[0][11:13]) * 60 + int(c[0][14:16])
    after = [c for c in px if mins(c) >= t]
    if i is None or not after:
        return {}
    pct = lambda x: round((x - price) / price * 100, 4)
    eod, sign = pct(after[-1][4]), 1 if side == "Buy" else -1
    out = {f"x_t{n}": pct(([c for c in after if mins(c) < t + n] or after)[-1][4]) for n in (60, 120)}
    out["x_sl"] = eod
    stop, target = price * 0.995, price * 1.01
    for c in after:                       # stop is checked first when one candle touches both
        if c[3] <= stop:
            out["x_sl"] = pct(min(c[1], stop))
            break
        if c[2] >= target:
            out["x_sl"] = pct(max(c[1], target))
            break
    rsi = m.calculate_rsi([b[3] for _, b in flat], 14)
    avg = average_line(rsi, 20, kind)
    # Wilder ATR14 on the 15-min candles
    atr, a = [], None
    for n, (_, b) in enumerate(flat):
        prev = flat[n - 1][1][3] if n else b[3]
        tr = max(b[1] - b[2], abs(b[1] - prev), abs(b[2] - prev))
        a = tr if a is None else (a * 13 + tr) / 14
        atr.append(a)
    later = [n for n in range(i + 1, len(flat)) if flat[n][0] == d]
    hit = next((n for n in later if None not in (rsi[n], avg[n]) and (rsi[n] - avg[n]) * sign < 0), None)
    out["x_rsi"] = eod if hit is None else pct(price + (flat[hit][1][3] - price) * sign)
    for k in (2, 3):
        peak, out[f"x_atr{k}"] = price, eod
        for n in later:
            b = flat[n][1]
            close = price + (b[3] - price) * sign
            if close < peak - k * atr[n - 1]:          # against the peak reached before this candle
                out[f"x_atr{k}"] = pct(close)
                break
            peak = max(peak, price + (b[1 if sign > 0 else 2] - price) * sign)
    return out


def exit_table(rows):
    done = [r for r in rows if r.get("ex")]
    labels = {**dict(m._EC_STRATS), **EXTRA}
    top = {}
    for r in done:       # "best on": trades where this rule gave the highest result
        hi = max(r["ex"].values())
        for k, v in r["ex"].items():
            top[k] = top.get(k, 0) + (v == hi)
    out = [{"rule": labels.get(k, k), "top": top.get(k, 0), **stats([{"pnl": r["ex"][k]} for r in done if k in r["ex"]])}
           for k in labels if any(k in r["ex"] for r in done)]
    move = sum(r["best"] for r in done) / len(done) if done else None
    return sorted(out, key=lambda x: x["total"], reverse=True), len(done), None if move is None else round(move, 3)


def stats(rows):
    wins = sum(r["pnl"] for r in rows if r["pnl"] > 0)
    loss = -sum(r["pnl"] for r in rows if r["pnl"] < 0)
    n = len(rows)
    return {"n": n, "win": round(100 * sum(r["pnl"] > 0 for r in rows) / n, 1) if n else None,
            "avg": round((wins - loss) / n, 3) if n else None, "total": round(wins - loss, 1),
            "pf": round(wins / loss, 2) if loss else None}


def worker(token, p, on, ignored, cfg):
    try:
        stocks, trades = m._fno_universe(), []
        job.update(total=len(stocks))
        for sym, key in stocks:
            try:
                trades += one_stock(sym, key, token, p, on, cfg)
            except Exception as e:
                job["failed"] += 1
                job["error"] = f"{sym}: {type(e).__name__} {e}"[:150]
            job["done"] += 1
        groups = []
        for label, ok_only in (("With entry recipes", True), ("All RSI crosses", False)):
            for side in ("Buy", "Sell", None):
                rows = [r for r in trades if (r["ok"] or not ok_only) and side in (None, r["side"])]
                groups.append({"group": label, "side": side or "Both", **stats(rows)})
        taken = sorted((r for r in trades if r["ok"]), key=lambda r: (r["date"], r["in"]), reverse=True)
        exits, replayed, move = exit_table(taken)
        taken = [{k: v for k, v in r.items() if k not in ("ex", "best")} for r in taken]
        job["result"] = {"exits": exits, "replayed": replayed, "move": move, "groups": groups, "trades": taken[:500], "taken": len(taken), "applied": on + [FILTERS[k] for k, v in (p.get("flt") or {}).items() if v],
                         "ignored": ignored, "kind": p["kind"], "from": str(p["start"]), "to": str(p["end"])}
        job["state"] = "done"
    except Exception as e:
        job.update(state="error", error=f"{type(e).__name__}: {e}"[:200])


def run():
    token = m.get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved. Log in to Upstox first."}), 400
    d = request.get_json(silent=True) or {}
    try:
        n = min(max(int(d.get("days", 30)), 5), 120)
    except (TypeError, ValueError):
        n = 30
    with lock:
        if job["state"] != "running":
            cfg = m.get_entry_rule()
            ticked = [i["key"] for i in m._entry_bar_state()["items"]
                      if i["on"] and (i["group"] == "gate" or cfg["enabled"])]
            end = (datetime.utcnow() + m.IST_OFFSET).date() - timedelta(days=1)
            p = {"flt": filters(), "exits": True, "end": end, "start": end - timedelta(days=n), "kind": "SMA" if d.get("kind") == "SMA" else "EMA",
                 "from": m.get_entry_time_filter(), "to": m.get_entry_cutoff_time()}
            job.update(state="running", done=0, total=0, failed=0, error=None, result=None)
            threading.Thread(target=worker, daemon=True, args=(
                token, p, [k for k in ticked if k in CAN], [k for k in ticked if k not in CAN], cfg)).start()
    return jsonify({"state": "running"})


sig = {"state": "idle", "done": 0, "total": 0, "failed": 0, "date": None, "items": []}


def scan_worker(token, p, on, cfg):
    """RSI crosses of the latest session (today once it has candles), shown as alert cards. Display only."""
    try:
        stocks, items = m._fno_universe(), []
        sig.update(total=len(stocks))
        today = str(p["end"])
        for n, (sym, key) in enumerate(stocks):
            if n % 10 == 0 and m._catchup_has_open():
                sig.update(state="stopped: a trade opened, so the scan was halted", items=[])
                return
            try:
                for r in one_stock(sym, key, token, {**p, "scan": True}, on, cfg):
                    name = f"RSI {p['kind']}20 {r['side']}"
                    items.append({"symbol": sym, "category": r["side"], "trigger_price": r["entry"], "triggered_at": r["in"],
                                  "scan_name": name + (" | recipe pass" if r["ok"] else " | recipe blocked"), "alert_name": name,
                                  "date": r["date"], "sector": m.get_sector(sym)})
            except Exception:
                sig["failed"] += 1
            sig["done"] += 1
        last = max((i["date"] for i in items), default=today)
        items = sorted((i for i in items if i["date"] == last), key=lambda i: i["triggered_at"], reverse=True)
        # only the latest closed 15-min candle (signals stop at 15:00, the last candle an entry is allowed on)
        now = datetime.utcnow() + m.IST_OFFSET
        t = min(555 + (now.hour * 60 + now.minute - 555) // 15 * 15, 900) if last == str(now.date()) else 900
        latest = f"{t // 60:02d}:{t % 60:02d}"
        items = [i for i in items if i["triggered_at"] == latest]
        prev = m._get_prev_closes(token) if last == today else {}
        for i in items:
            pc = prev.get(i["symbol"])
            i["pct_change_today"] = round((i["trigger_price"] - pc) / pc * 100, 2) if pc else None
        sig.update(state="done", date=last, items=items)
    except Exception as e:
        sig.update(state="error: " + type(e).__name__)


def signals():
    token = m.get_setting("upstox_access_token")
    if request.method == "POST":
        if not token:
            return jsonify({"error": "No Upstox token saved. Log in to Upstox first."}), 400
        if m._catchup_has_open():
            return jsonify({"error": "Scan blocked: a trade is open. Scan again after it closes."}), 409
        with lock:
            if sig["state"] != "running" and job["state"] != "running":
                cfg = m.get_entry_rule()
                on = [i["key"] for i in m._entry_bar_state()["items"]
                      if i["on"] and i["key"] in CAN and (i["group"] == "gate" or cfg["enabled"])]
                end = (datetime.utcnow() + m.IST_OFFSET).date()
                kind = "SMA" if (request.get_json(silent=True) or {}).get("kind") == "SMA" else "EMA"
                p = {"flt": filters(), "end": end, "start": end - timedelta(days=7), "kind": kind,
                     "from": m.get_entry_time_filter(), "to": m.get_entry_cutoff_time()}
                sig.update(state="running", done=0, total=0, failed=0, date=None, items=[])
                threading.Thread(target=scan_worker, args=(token, p, on, cfg), daemon=True).start()
    items = [dict(i) for i in sig["items"]]
    if items:
        d = sig["date"]
        live = d == (datetime.utcnow() + m.IST_OFFSET).strftime("%Y-%m-%d")
        # the same badge steps, in the same order, as /api/alerts
        m._attach_volume_readings(items, token, live)
        for f in (m._attach_sector_0925, m._attach_daily_ib, m._attach_daily_ema5, m._attach_daily_brk,
                  m._attach_stock_flow, m._attach_ib5_lowvol):
            f(items, d, token)
        m._attach_sector_flow(items, d)
        m._attach_fno_rank(items, token, live)
        m._attach_oi_trend(items, token, live)
        m._attach_fut_spot(items, live)
        m._attach_lot_value(items)
        m._attach_range16(items, token)
    return jsonify({**sig, "items": items})


def enter():
    """Manual Enter for one scanned signal: same checks and entry path as the Dashboard's Enter. Today's signals only."""
    d = request.get_json(silent=True) or {}
    sym, side = str(d.get("symbol") or "").upper(), d.get("category")
    fail = lambda msg, code=409: (jsonify({"status": "error", "message": msg}), code)
    hit = next((i for i in sig["items"] if i["symbol"] == sym and i["category"] == side), None)
    if not hit or hit["date"] != (datetime.utcnow() + m.IST_OFFSET).strftime("%Y-%m-%d"):
        return fail("Only today's signals can be entered. Scan again.")
    auto_exit = m.get_auto_exit_time()
    if auto_exit and m._ist_hhmm() >= auto_exit:
        return fail(f"Auto-exit time ({auto_exit} IST) has passed.")
    token, key = m.get_setting("upstox_access_token"), m.get_instrument_key(sym)
    price = float((m.get_ltp(key, token) if token and key else 0) or 0)
    if price <= 0:
        return fail("Could not get a live price for this stock.", 400)
    created, why = m._open_trade_if_free(sym, side, price, alert_name=hit["alert_name"], scan_name="RSI Setup")
    if not created:
        return fail(why or "Entry was skipped", 422)
    return jsonify({"status": "ok", "symbol": sym, "category": side})


_warm = {}          # symbol -> (date, past sessions' 15-min closes); small enough to keep all day
_auto = {"last": None, "note": ""}


def auto_enter(sym, side, price, name, strong_only=False):
    """Same checks, in the same order, as an automatic Chartink alert."""
    skip = None
    if not (m.get_buy_alerts_enabled() if side == "Buy" else m.get_sell_alerts_enabled()):
        skip = f"{side} alerts are switched off"
    elif not m.is_after_entry_time_filter():
        skip = "before the entry time"
    else:
        skip = m.new_entry_blocked_by_clock()
    if skip:
        return skip
    if strong_only or m.get_volume_entry_enabled():
        m._volume_gated_entry(sym, side, price, name, "RSI Setup")    # Strong only, then the normal open
        return "sent to the volume rule"
    created, why = m._open_trade_if_free(sym, side, price, alert_name=name, scan_name="RSI Setup")
    return "TRADED" if created else why


def auto_scan(token, kind, date, boundary):
    """boundary = minute of day at which the latest 15-min candle closed."""
    today, flt = str(date), filters()
    sig.update(date=today, items=[])          # cards show the latest candle only
    for sym, key in m._fno_universe():
        try:
            if _warm.get(sym, ("",))[0] != today:
                days = {}
                for c in fetch(key, "minutes/5", date - timedelta(days=20), date - timedelta(days=1), token):
                    if c[0][11:16] < "15:15":
                        days.setdefault(c[0][:10], []).append(c)
                _warm[sym] = (today, [x[3] for d in sorted(days) for x in bars15(days[d])])
            live = m._vol_fetch_candles("https://api.upstox.com/v3/historical-candle/intraday/"
                                        f"{urllib.parse.quote(key, safe='|')}/minutes/5", token)
            bars = [x for x in bars15([c for c in live if c[0][:10] == today]) if x[0] + 15 <= boundary]
            time.sleep(0.15)
            if not bars or bars[-1][0] + 15 != boundary:
                continue
            rsi = m.calculate_rsi(_warm[sym][1] + [x[3] for x in bars], 14)
            avg = average_line(rsi, 20, kind)
            if len(rsi) < 2 or None in (rsi[-2], avg[-2]):
                continue
            before, now = rsi[-2] - avg[-2], rsi[-1] - avg[-1]
            side = "Buy" if before <= 0 < now else "Sell" if before >= 0 > now else None
            if not side:
                continue
            name, price = f"RSI {kind}20 {side}", bars[-1][3]
            ist = datetime.utcnow() + m.IST_OFFSET
            late = ist.hour * 60 + ist.minute - boundary > 6
            n0, sign = len(_warm[sym][1]), 1 if side == "Buy" else -1
            first = not any(None not in (rsi[j - 1], avg[j - 1]) and (rsi[j - 1] - avg[j - 1]) * sign <= 0 < (rsi[j] - avg[j]) * sign
                            for j in range(max(n0, 1), len(rsi) - 1))
            fails = setup_fails(flt, side, boundary, rsi[-1], first)
            result = ("blocked: " + ", ".join(fails) if fails else "found too late to enter" if late
                      else auto_enter(sym, side, price, name, flt["vol"]))
            sig["items"].insert(0, {"symbol": sym, "category": side, "trigger_price": price, "date": today,
                                    "triggered_at": f"{boundary // 60:02d}:{boundary % 60:02d}", "alert_name": name,
                                    "scan_name": f"{name} | {result}", "sector": m.get_sector(sym)})
        except Exception as e:
            _auto["note"] = f"{sym}: {type(e).__name__}"


def auto_tick():
    now = datetime.utcnow() + m.IST_OFFSET
    mins = now.hour * 60 + now.minute
    boundary = 555 + (mins - 555) // 15 * 15
    stamp = (now.date(), boundary)
    if (now.weekday() > 4 or not 570 <= boundary < 915 or mins - boundary > 4 or _auto["last"] == stamp
            or (mins == boundary and now.second < 20) or m.get_setting("rsi_auto_enabled") != "true"):
        return
    if m._catchup_has_open():
        _auto["note"] = "RSI scan paused: a trade is open"
        return
    if _auto["note"].startswith("RSI scan paused"):
        _auto["note"] = ""
    token = m.get_setting("upstox_access_token")
    if token:
        _auto["last"] = stamp
        auto_scan(token, m.get_setting("rsi_auto_kind") or "EMA", now.date(), boundary)


def auto_loop():
    while True:
        time.sleep(10)
        try:
            auto_tick()
        except Exception as e:
            _auto["note"] = f"{type(e).__name__}: {e}"[:120]


def auto():
    if request.method == "POST":
        d = request.get_json(silent=True) or {}
        m.set_setting("rsi_auto_kind", "SMA" if d.get("kind") == "SMA" else "EMA")
        m.set_setting("rsi_auto_enabled", "true" if d.get("on") else "false")
    return jsonify({"on": m.get_setting("rsi_auto_enabled") == "true", "kind": m.get_setting("rsi_auto_kind") or "EMA",
                    "live": m.get_live_trading_enabled(), "note": _auto["note"]})


def csv_trades(text):
    """The 'Trades with recipes' section of this page's own CSV."""
    lines = text.lstrip("\ufeff").splitlines()
    head = next(i for i, x in enumerate(lines) if x.startswith('"DATE","STOCK"'))
    out = []
    for r in csv.DictReader(lines[head:]):
        if not r.get("RESULT"):
            break
        h, mm = r["ENTRY TIME"].split(":")
        out.append({"date": r["DATE"], "symbol": r["STOCK"], "side": r["SIDE"], "in": r["ENTRY TIME"], "t": int(h) * 60 + int(mm),
                    "entry": float(r["ENTRY"]), "rsi": r["RSI"], "out": r["EXIT TIME"], "exit": r["EXIT"], "why": r["REASON"],
                    "pnl": float(r["RESULT"].rstrip("%"))})
    return out


_done = {}          # trades already replayed, so a second upload only fetches what is missing


def replay_worker(token, trades):
    """Only the CSV's own trades: no RSI scan."""
    try:
        by_sym, why = {}, {}
        for r in trades:
            r["id"] = (r["date"], r["symbol"], r["side"], r["t"], r["entry"])
            r["ex"], r["best"] = _done.get(r["id"], ({}, None))
            by_sym.setdefault(r["symbol"], []).append(r)
        job.update(total=len(by_sym))

        def note(sym, e):
            reason = f"{type(e).__name__} {e}"[:80]
            why[reason] = why.get(reason, 0) + 1
            job["failed"] += 1
            job["error"] = f"{sym}: {reason}"

        for sym, rows in by_sym.items():
            todo = [r for r in rows if not r["ex"]]
            try:
                if todo:
                    key = m.get_instrument_key(sym)
                    first, last = (datetime.strptime(f(r["date"] for r in todo), "%Y-%m-%d").date() for f in (min, max))
                    days = {}
                    for c in fetch(key, "minutes/5", first - timedelta(days=20), last, token):
                        if c[0][11:16] < "15:15":
                            days.setdefault(c[0][:10], []).append(c)
                    order = sorted(days)
            except Exception as e:
                note(sym, e)
                todo = []
            for r in todo:
                try:
                    r["ex"], r["best"] = replay(sym, key, token, r["date"], r["side"], r["t"], r["entry"], days, order)
                    if r["ex"]:
                        _done[r["id"]] = (r["ex"], r["best"])
                    else:
                        note(sym, ValueError("no 1-minute candles returned"))
                except Exception as e:
                    note(sym, e)
            job["done"] += 1
        exits, replayed, move = exit_table(trades)
        shown = [{k: v for k, v in r.items() if k not in ("ex", "best", "t", "id")} for r in trades]
        dates = [r["date"] for r in trades]
        missing = "; ".join(f"{n} x {k}" for k, n in sorted(why.items(), key=lambda x: -x[1])[:3])
        job["result"] = {"exits": exits, "replayed": replayed, "move": move, "missing": missing, "groups": [], "trades": shown, "taken": len(shown),
                         "applied": ["as in the CSV"], "ignored": [], "kind": "(CSV)", "from": min(dates), "to": max(dates)}
        job["state"] = "done"
    except Exception as e:
        job.update(state="error", error=f"{type(e).__name__}: {e}"[:200])


def replay_csv():
    token = m.get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved. Log in to Upstox first."}), 400
    try:
        trades = csv_trades((request.get_json(silent=True) or {}).get("csv") or "")
        assert trades
    except Exception:
        return jsonify({"error": "That is not an RSI Setup CSV with trades in it."}), 400
    with lock:
        if job["state"] == "running":
            return jsonify({"error": "A run is already going. Wait for it, or restart the service."}), 409
        job.update(state="running", done=0, total=0, failed=0, error=None, result=None)
        threading.Thread(target=replay_worker, args=(token, trades), daemon=True).start()
    return jsonify({"state": "running"})


def register(main_module):
    global m
    m = main_module
    m.app.add_url_rule("/api/rsi-setup/signals", "rsi_signals", signals, methods=["GET", "POST"])
    m.app.add_url_rule("/api/rsi-setup/enter", "rsi_enter", enter, methods=["POST"])
    m.app.add_url_rule("/api/rsi-setup/auto", "rsi_auto", auto, methods=["GET", "POST"])
    threading.Thread(target=auto_loop, daemon=True).start()
    m.app.add_url_rule("/api/rsi-setup/replay", "rsi_replay", replay_csv, methods=["POST"])
    m.app.add_url_rule("/api/rsi-setup/filters", "rsi_filters", filters_api, methods=["GET", "POST"])
    m.app.add_url_rule("/rsi-setup", "rsi_setup", lambda: render_template("rsi_setup.html"))
    m.app.add_url_rule("/api/rsi-setup/run", "rsi_run", run, methods=["POST"])
    m.app.add_url_rule("/api/rsi-setup/status", "rsi_status", lambda: jsonify(job))
