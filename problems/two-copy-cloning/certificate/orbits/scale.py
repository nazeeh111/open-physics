#!/usr/bin/env python3
"""Find or exclude a nonnegative multiplier for a proposed increase of the comparison.

The test is exact for the four endpoint inequalities in the paper. A failed
test is about this proof family only. No lower witness is inferred.
"""

import argparse
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from math import ceil, lcm
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
APP = run_path(str(HERE / "check.py"))
SHORT = run_path(str(HERE.parent / "short/check.py"))
INC = SHORT["INC"]
THRESHOLD = SHORT["INTERVAL"]["threshold"]
A, B = INC["A0"], INC["A1"]
MASSES, H = APP["MASSES"], APP["H"]
CLASSES = [(0, 0), (0, 1), (0, 3), (1, 1), (1, 2)]
FLOOR = Q("2.29955863")/4


def prices(a, h):
    b = Q(1, 2)-a
    vals = [a, (a*h+b/h)/4, a/4, b, b/2]
    scale = lcm(*(x.denominator for x in vals))
    return dict(zip(CLASSES, (int(x*scale) for x in vals))), scale


def lines(fixed, step, price, cost):
    """Write cost + sum p[k] |fixed[k]+x step[k]| as a maximum of lines.

    The two bare coefficients are always used with their signs. The
    endpoints and slope changes here are all integers until the sort.
    """
    c, d = cost, 0
    jumps = []
    for k in fixed.keys() | step.keys():
        u, v = fixed.get(k, 0), step.get(k, 0)
        p = price[k[:2]]
        if k in (A, B):
            c += p*u
            d += p*v
            continue
        c += p*abs(u)
        d += p*(v if u > 0 else -v if u < 0 else abs(v))
        if u*v < 0:
            jumps.append((Q(-u, v), 2*p*abs(u), 2*p*abs(v)))
    yield c, d
    for _, lost, gained in sorted(jumps):
        c -= lost
        d += gained
        yield c, d


def feasible(curves):
    """Return the open positive interval solving every strict inequality."""
    lo, hi = Q(0), None
    for curve in curves:
        for c, d in curve:
            if d < 0:
                if c > 0:
                    lo = max(lo, Q(-c, d))
            elif d > 0:
                x = Q(-c, d)
                hi = x if hi is None else min(x, hi)
            elif c >= 0:
                return None
            if hi is not None and lo >= hi:
                return None
    return lo, hi


def add(base, step, alpha):
    """Represent the combined coefficients with denominator alpha.denominator."""
    a, b = alpha.numerator, alpha.denominator
    return Counter({k: b*base.get(k, 0) + a*step.get(k, 0)
                    for k in base.keys() | step.keys()})


def endpoint(pair, change, tail, z):
    f, den = SHORT["evaluate"](pair, z)
    g, den2 = SHORT["evaluate"](change, z)
    if den != den2:
        raise ArithmeticError("inconsistent units")
    unit = SHORT["SCALE"]*den
    for mass in MASSES:
        prices_at, scale = prices(mass, H)
        fee = sum(prices_at[k]*t*81*den for k, t in zip(CLASSES, tail, strict=True))
        target = z*scale*unit
        if target.denominator != 1:
            raise ArithmeticError("trial denominator")
        yield f, g, prices_at, fee-int(target), scale*unit


def excess(f, g, price, cost, unit, alpha):
    h = add(f, g, alpha)
    diag, fees, _ = INC["totals"](h)
    head = price[(0, 0)]*diag[0] + price[(1, 1)]*diag[1]
    total = head + sum(price[k]*v for k, v in zip(CLASSES, fees, strict=True))
    return (Q(total, alpha.denominator)+cost)/unit


def decimal(n, places):
    """Format n / 10**places without floating point or a precision limit."""
    if not places:
        return str(n)
    digits = str(n).zfill(places+1)
    return digits[:-places]+"."+digits[-places:]


def simple(lo, hi):
    """Choose a positive terminating decimal with as few places as possible."""
    if lo < 0 or hi is not None and lo >= hi:
        raise ValueError("empty positive interval")
    places = 0
    d = 1
    while True:
        left = int(lo*d)+1
        if hi is None or left < hi*d:
            if hi is None:
                n = left
            else:
                n = (left+ceil(hi*d)-1)//2
            return decimal(n, places)
        places += 1
        d *= 10


def first_on_grid(probe, places, start=FLOOR, stop=SHORT["CUT"], hint=APP["CUT"]):
    """Smallest passing grid point in [start, stop), for a monotone trial test.

    The high end of the rectangle is fixed. Shrinking the rectangle
    preserves strict negativity, so feasibility can change only once.
    A hint selects the first probe. It is never accepted without a check.
    """
    if type(places) is not int or places < 0:
        raise ValueError("decimal places must be a nonnegative integer")
    d = 10**places
    first, last = ceil(start*d), ceil(stop*d)-1
    if first > last:
        return None
    x = min(last, max(first, ceil(hint*d)))
    answer = probe(Q(x, d))
    if answer is None:
        if x == last:
            return None
        a, b = x, last
        answer = probe(Q(b, d))
        if answer is None:
            return None
    elif x == first:
        return decimal(x, places), answer
    else:
        previous = probe(Q(x-1, d))
        if previous is None:
            return decimal(x, places), answer
        a, b, answer = first-1, x-1, previous
    while b-a > 1:
        mid = (a+b)//2
        result = probe(Q(mid, d))
        if result is None:
            a = mid
        else:
            b, answer = mid, result
    return decimal(b, places), answer


def trial(pair, change, tail, cut):
    """Either give a strictly negative four-corner certificate or exclude this scale test."""
    if not FLOOR <= cut < SHORT["CUT"]:
        raise ValueError(f"use a probability in [{FLOOR}, {SHORT['CUT']})")
    rows = [row for z in (4*cut, 4*SHORT["CUT"])
            for row in endpoint(pair, change, tail, z)]
    region = feasible(lines(*row[:4]) for row in rows)
    if region is None:
        return None
    lo, hi = region
    chosen = "1" if lo < 1 and (hi is None or hi > 1) else simple(lo, hi)
    alpha = Q(chosen)
    gaps = [excess(*row, alpha) for row in rows]
    if max(gaps) >= 0:
        raise ArithmeticError("direct residuals contradict the line test")
    return {"cut": str(cut), "scale": str(alpha), "decimal_scale": chosen,
            "strict_positive_interval": [str(lo), None if hi is None else str(hi)],
            "residuals": list(map(str, gaps))}


def load_pair(extra):
    pair, tail = APP["previous"](SHORT, HERE.parents[1], HERE / "base.json.gz")
    raw = (HERE / "columns.json.gz").read_bytes()
    if APP["sha256"](raw).hexdigest() != APP["INPUT"]:
        raise ValueError("published column digest")
    data = json.loads(gzip.decompress(raw))
    APP["structure"](data)
    direction = APP["contributions"](SHORT, data)
    if extra is not None:
        direction = APP["scaled"](direction)
        pair = [add(f, g, Q(1)) for f, g in zip(pair, direction, strict=True)]
        proposal = json.loads(sys.stdin.read() if extra == "-" else Path(extra).read_text(encoding="utf-8"))
        direction = APP["contributions"](SHORT, proposal)
    if any(len(a)+len(b) > 4 for row in direction for (_, _, a, b), v in row.items() if v):
        raise ValueError("proposal has a remaining word above length four")
    return pair, direction, tail


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("threshold", type=THRESHOLD, nargs="*", help="exact trial probabilities")
    arg.add_argument("--places", type=int, metavar="N",
                     help="find the smallest passing trial with N decimal places")
    arg.add_argument("--extra", metavar="FILE",
                     help="one more group of squares and identities as JSON, or - for stdin")
    arg.add_argument("--json", action="store_true")
    args = arg.parse_args()
    if bool(args.threshold) == (args.places is not None):
        arg.error("give trial thresholds or --places N")
    if args.places is not None and args.places < 0:
        arg.error("decimal places must be nonnegative")
    try:
        for t in args.threshold:
            if not FLOOR <= t < SHORT["CUT"]:
                raise ValueError("threshold must be at least 0.5748896575 and below 0.57488966429732551")
        payload = load_pair(args.extra)
        if args.places is not None:
            found = first_on_grid(lambda t: trial(*payload, t), args.places)
            if args.json:
                result = None if found is None else {"threshold": found[0], "proof": found[1]}
                print(json.dumps({"places": args.places, "first": result}, indent=2))
            elif found is None:
                print("No grid point passes this test in the comparison interval.")
            else:
                print("Smallest passing threshold", found[0])
                print("Positive multiplier", found[1]["decimal_scale"])
            return
        results = []
        for t in args.threshold:
            result = trial(*payload, t)
            results.append({"threshold": str(t), "proof": result})
            if args.json:
                continue
            if result is None:
                print(t, "No multiplier gives all four strict signs in this test.")
            else:
                print(t, "Strict upper bound. Multiplier", result["decimal_scale"])
        if args.json:
            print(json.dumps(results, indent=2))
    except (OSError, ValueError, KeyError, TypeError, ArithmeticError, IndexError) as exc:
        arg.error(str(exc))


if __name__ == "__main__":
    main()
