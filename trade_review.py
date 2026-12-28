"""Trade Review (/trade-review): winners vs losers among your own CLOSED paper trades. Read-only."""
import math
from datetime import datetime
from flask import jsonify, render_template, request

m = None
FMT = "%Y-%m-%d %H:%M:%S"


def when(s):
    try:
        return datetime.strptime(str(s)[:19].replace("T", " "), FMT)
    except ValueError:
        return None


def stats(rows):
    p = [r["net"] for r in rows]
    n = len(p)
    avg = sum(p) / n
    half = 1.96 * math.sqrt(sum((x - avg) ** 2 for x in p) / (n - 1) / n) if n > 1 else None
    loss = -sum(x for x in p if x < 0)
    verdict = ("too few" if n < 30 else "positive" if avg - half > 0 else "negative" if avg + half < 0 else "could be luck")
    return {"n": n, "win": round(100 * sum(x > 0 for x in p) / n, 1), "avg": round(avg, 2),
            "range": None if half is None else f"{avg - half:.2f} to {avg + half:.2f}", "verdict": verdict,
            "pf": round(sum(x for x in p if x > 0) / loss, 2) if loss else None,
            "rs": round(sum(r["pnl"] or 0 for r in rows))}


def data():
    try:
        cost = min(max(float(request.args.get("cost", 0)), 0), 20)
    except ValueError:
        cost = 0
    with m.get_db() as conn:
        rows = [dict(r) for r in conn.execute("SELECT * FROM paper_trades WHERE status = 'CLOSED' ORDER BY id").fetchall()]
    rows = [r for r in rows if r.get("pnl_pct") is not None]
    for r in rows:
        r["net"] = r["pnl_pct"] - cost
        a, b = when(r.get("entry_time")), when(r.get("exit_time"))
        r["mins"] = (b - a).total_seconds() / 60 if a and b else None
        r["hour"] = f"{a.hour:02d}:00" if a else "unknown"
    held = lambda v: "unknown" if v is None else "under 15 min" if v < 15 else "15-45 min" if v < 45 else "45-120 min" if v < 120 else "over 2 hours"
    keys = {"Setup": lambda r: r.get("scan_name") or r.get("alert_name") or "unknown",
            "Side": lambda r: r.get("direction") or "unknown",
            "Entry hour": lambda r: r["hour"],
            "Entry volume badge": lambda r: r.get("entry_volume_label") or "not recorded",
            "Exit reason": lambda r: str(r.get("exit_reason") or "unknown").split(" (")[0].split(":")[0][:40],
            "Time held": lambda r: held(r["mins"])}
    groups = {}
    for title, key in keys.items():
        buckets = {}
        for r in rows:
            buckets.setdefault(key(r), []).append(r)
        groups[title] = sorted(({"name": k, **stats(v)} for k, v in buckets.items()), key=lambda g: -g["n"])
    compare = []
    for label, field in (("Entry RSI", "entry_rsi"), ("Entry volume (x)", "entry_volume_ratio"),
                         ("9:15 volume (x)", "entry_fc_ratio"), ("Minutes held", "mins"), ("Worst dip (%)", "mae_pct")):
        out = {"name": label}
        for side, keep in (("winners", True), ("losers", False)):
            vals = [r[field] for r in rows if (r["net"] > 0) == keep and r.get(field) is not None]
            out[side] = f"{sum(vals) / len(vals):.2f} ({len(vals)})" if vals else "-"
        compare.append(out)
    return jsonify({"all": stats(rows) if rows else None, "groups": groups, "compare": compare})


def register(main_module):
    global m
    m = main_module
    m.app.add_url_rule("/trade-review", "trade_review", lambda: render_template("trade_review.html"))
    m.app.add_url_rule("/api/trade-review", "trade_review_data", data)
