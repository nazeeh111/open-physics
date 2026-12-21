#!/usr/bin/env python3
"""Supporting forms from shifted Gram rows. Only integers are used here."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import gzip
import json

HERE = Path(__file__).resolve().parent
LEDGER = run_path(str(HERE / "ledger.py"))
BASE = LEDGER["CORE"]
V = LEDGER["WORDS"]
check = LEDGER["CHECK"]
D = LEDGER["D"]
L = 10**15
K = 10**20
SCALE = L**2 * D**2
UNIT = SCALE // K
SOURCE = "40e4472afde122445b8d4782b0bb468c1bd70358314196adf9a5b8f42e0666f7"
TARGET = 2299558953600
COUNTS = (256, 489)


def read():
    blob = (HERE / "projection.json.gz").read_bytes()
    check(LEDGER["digest"](blob) == SOURCE, "projection digest")
    p = json.loads(gzip.decompress(blob))
    check((p["denominator"], p["units"], p["at"]) == (L, K, TARGET), "scales")
    check(len(p["blocks"]) == 3, "shifted blocks")
    check((len(p["zeros"]), len(p["eigen"])) == COUNTS, "equation counts")
    check(UNIT * K == SCALE and UNIT % 10**12 == 0, "division")
    return p


def pack(a, bits):
    z = 0
    for x in reversed(a):
        z = (z << bits) + x
    return z


def unpack(z, n, bits):
    mask, half = (1 << bits) - 1, 1 << (bits - 1)
    a = []
    for _ in range(n):
        x = ((z + half) & mask) - half
        z = (z - x) >> bits
        a.append(x)
    check(z == 0, "packed remainder")
    return a


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def product(f, d, t):
    """Exact 4 (F F^T - diag(d)) T. Pack only the columns of T.

    Linearity holds as an integer identity even for intermediate values
    outside a digit. Each final digit is bounded in absolute value by
    4 n (n max|F|^2 + max|d|) max|T|, less than half the radix.
    """
    n, m = len(f), len(t[0])
    check(len(t) == len(d) == n and all(len(r) == n for r in f), "product dimensions")
    h = max(map(abs, d)) + n*max(max(map(abs, r)) for r in f)**2
    bound = 4*n*h*max(max(map(abs, r)) for r in t)
    bits = 2 + bound.bit_length()
    z = [pack(r, bits) for r in t]
    v = [dot(col, z) for col in zip(*f, strict=True)]
    return [unpack(4*(dot(row, v)-w*u), m, bits)
            for row, w, u in zip(f, d, z, strict=True)]


def weights(f, d, anchors, t, c):
    """Coefficient of each pair of a descriptor and an anchor."""
    n, m = len(f), len(anchors)
    for a, k in [(t, n), (c, m)]:
        check(len(a) == k and all(len(row) == m for row in a), "matrix dimensions")
        check(all(type(x) is int for row in a for x in row), "integer matrix")
    w = product(f, d, t)
    z = [[2*L*x for x in row] for row in w]
    u = list(zip(*t, strict=True))
    r = list(zip(*w, strict=True))
    for i, k in enumerate(anchors):
        for j in range(m):
            h = dot(u[i], r[j])
            check(h == dot(u[j], r[i]), "symmetric penalty")
            z[k][j] -= h + D**2*dot(c[i], c[j])
    return z


def lower(blocks, p):
    """Extra terms in a lower bound on 4 L^2 times the square sum."""
    out = Counter()
    for n, ((desc, f, data), (t, c), count) in enumerate(
            zip(blocks[:3], p["blocks"], (34, 18, 6), strict=True)):
        rows = [(V["checked_row"](r), i, j) for r, i, j in desc]
        anchors = [j for j, ((_, a, b), _, _) in enumerate(rows) if len(a)+len(b) <= 1]
        check(len(anchors) == count, "anchor count")
        z = weights(f, [u*v for u, v in data], anchors, t, c)
        for (left, i, j), w in zip(rows, z, strict=True):
            for k, x in zip(anchors, w, strict=True):
                if x == 0:
                    continue
                right, a, b = rows[k]
                for v, y in V["relative_orbit"](right, i, j, a, b):
                    tag, sign = V["entry"](left, v)
                    if sign:
                        out[tag] += sign*x*y
        print("Shifted block", n+1, len(f), count, flush=True)
    return out


def equations(p):
    """Return the additions at TARGET and a bound on their total slope."""
    out = Counter()
    for row in p["zeros"]:
        BASE["equation"](out, row)
    u, v = map(V["integer"], p["masses"])
    change = Counter({(0, 0, (), ()): u, (1, 1, (), ()): v})
    out[0, 0, (), ()] -= u
    out[1, 1, (), ()] -= v
    out[0, 1, (), ()] -= 2*(u+v)
    out[0, 3, (), ()] -= u
    out[1, 2, (), ()] -= v
    limit = abs(u) + abs(v)
    for tag, reverse, weight in p["eigen"]:
        x, y, a, b = V["checked_key"](tag)
        w = V["integer"](weight)
        check(V["integer"](reverse) in (0, 1), "orientation")
        change[x, y, a, b] -= 16*w
        limit += 16*abs(w)
        if reverse:
            w *= V["sign"](V["charge"](a), V["charge"](b))
            x, y, a, b = y, x, a[::-1], b[::-1]
        BASE["half"](out, x, y, a, b, w)
    z = Counter({key: a*UNIT for key, a in out.items()})
    for key, a in change.items():
        z[key] += a*TARGET*(UNIT // 10**12)
    return z, limit


def additions(blocks, fees, p):
    z, slope = equations(p)
    z.subtract(lower(blocks, p))
    for i, v in enumerate(fees):
        z[i, i, (), ()] -= L**2*v
    return z, slope


def compare(out, slope):
    a, b = [out.pop((i, i, (), ())) for i in (0, 1)]
    parts = Counter()
    for t, y in out.items():
        if y:
            parts[t[:2]] += abs(y)
    groups = ((0, 0), (0, 1), (0, 3), (1, 1), (1, 2))
    check(set(parts) <= set(groups), "unrecognized class")
    aa, ab, ac, bb, bc = [parts[k] for k in groups]
    x = a+aa+F(ac+ab, 4)
    y = b+bb+F(bc, 2)+F(ab, 4)
    bound = F(max(7*x+9*y, 8*x+8*y), 32)
    q = F(TARGET, 10**12)
    rate = 4*L**2*LEDGER["COST"] + F(9, 32)*UNIT*slope
    print("Projected diagonal", a, b, flush=True)
    print("Classes 00 01 03 11 12", aa, ab, ac, bb, bc, flush=True)
    print("Residual", sum(parts.values()), "slope multiplier", slope, flush=True)
    print("Comparison", bound/SCALE, "slope fraction", rate/SCALE, flush=True)
    check(F(5197, 1000) <= 4*(q-1) and q < LEDGER["B"] and
          bound < q*SCALE and rate < SCALE, "final comparison")
    print("Strict upper bound", q/4, flush=True)
    return q/4
