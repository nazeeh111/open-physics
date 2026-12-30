#!/usr/bin/env python3
"""Optimize a guaranteed angular mesh for rational boxes, using exact arithmetic.

Each row [left, right, height] is in units of pi. The angle can vary anywhere
in [left, right] and the angular height in [0, height]. Rows are independent.
All input numbers except the integer k are rational strings or integers.
Run with python3 -B software/mesh.py cases/boxes.json.
"""
from bisect import insort
from fractions import Fraction as F
from itertools import groupby
from json import dumps, loads
from pathlib import Path
from sys import argv


def number(x):
    if isinstance(x, bool) or not isinstance(x, (int, str)):
        raise ValueError("Use a rational string or an integer")
    return F(x)


def decode(raw):
    def distinct(pairs):
        out = {}
        for key, val in pairs:
            if key in out:
                raise ValueError(f"Repeated JSON key {key}")
            out[key] = val
        return out
    return loads(raw, object_pairs_hook=distinct)


def parse(data):
    if not isinstance(data, dict) or set(data) != {"k","roots"}:
        raise ValueError("Expected an object with exactly k and roots")
    if not isinstance(data["roots"], list) or not all(
        isinstance(row,list) and len(row)==3 for row in data["roots"]
    ):
        raise ValueError("Each row of the roots list must be an array of length three")
    k = data["k"]
    if isinstance(k, bool) or not isinstance(k, int) or k < 2:
        raise ValueError("k must be an integer at least two")
    rows = [tuple(map(number, row)) for row in data["roots"]]
    if not rows or any(not (0 <= l <= u <= 1 and b >= 0) for l, u, b in rows):
        raise ValueError("Require a nonempty list with 0 <= left <= right <= 1 and height >= 0")
    return k, rows


def allowed(w):
    """Is pi*w <= 1? Bound pi by Machin's formula with alternating remainders."""
    if w <= 0:
        return True
    if w >= F(1, 3):
        return False
    if w <= F(1, 4):
        return True
    a = b = F(0)
    j = 0
    while True:
        term = lambda d, t: F((-1)**t, (2*t + 1)*d**(2*t+1))
        a += term(5, j)
        b += term(239, j)
        j += 1
        a1, b1 = a + term(5, j), b + term(239, j)
        lo = 16*min(a, a1) - 4*max(b, b1)
        hi = 16*max(a, a1) - 4*min(b, b1)
        if hi*w <= 1:
            return True
        if lo*w >= 1:  # pi is irrational and w is a positive rational
            return False


def cover(active, K):
    """Least widths (in units pi) for counts 1 .. K on the fixed eligible list."""
    # Rows in decreasing order of left endpoint. Before adding a tie group
    # we have exactly the rows whose left endpoints strictly exceed that tie.
    widths = [F(0)]*K
    smallest = []
    for l, ties in groupby(active, key=lambda z: z[0]):
        for j in range(K):
            u = smallest[j] if j < len(smallest) else F(1)
            widths[j] = max(widths[j], u-l)
        for _, u, _ in ties:
            insort(smallest, u)
            if len(smallest) > K:
                smallest.pop()
    # The separate closed window starting at zero includes ties at zero.
    for j in range(K):
        widths[j] = max(widths[j], smallest[j] if j < len(smallest) else F(1))
    return widths


def table(k, rows):
    n = len(rows)
    K = min(n, k)
    ordered = sorted(rows, key=lambda z: -z[0])
    best = [F(1)]*K
    for h in sorted({b for l,u,b in rows if b < F(1,3)}):
        active = [row for row in ordered if row[2] <= h]
        for i, width in enumerate(cover(active, K)):
            best[i] = min(best[i], max(width, h))
    return [w if allowed(w) else None for w in best]


def optimize(data):
    k, rows = parse(data)
    n = len(rows)
    widths = table(k, rows)
    candidates = [(n*w/m, w, m) for m,w in enumerate(widths, 1) if w is not None]
    out = {"n": n, "k": k,
           "widths_over_pi": [None if w is None else str(w) for w in widths]}
    if not candidates:
        out["mesh"] = None
        return out
    D, w, m = min(candidates)
    out["mesh"] = {"m":m, "g_over_pi":str(w), "D_over_pi":str(D),
                   "eligible_rows_one_based":[i for i,(_,_,h) in enumerate(rows,1) if h <= w]}
    return out


if __name__ == "__main__":
    if len(argv) != 2:
        raise SystemExit("Usage: python3 -B software/mesh.py INPUT.json")
    try:
        result = optimize(decode(Path(argv[1]).read_text(encoding="utf-8")))
    except (OSError, ValueError, ZeroDivisionError) as exc:
        raise SystemExit(f"Invalid input: {exc}") from None
    print(dumps(result, indent=2))
