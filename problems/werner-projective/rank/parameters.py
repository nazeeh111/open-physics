"""Exact coefficients and scalar checks for the rank and factorization bounds."""

import json
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

from project import D, K, V

HASH = "52aca7c6d85615e9bf999a9b146a9b6f09e680bbc351aae95dda8bd8d661917b"


def read():
    raw = Path(__file__).with_name("parameters.json").read_bytes()
    if sha256(raw).hexdigest() != HASH:
        raise ValueError("Unexpected parameters")
    rows = json.loads(raw)
    assert len(rows) == 10 and all(
        len(r) == 9 and all(type(x) is int for x in r) for r in rows
    )
    pos = 0
    for row in rows:
        i, j, k = row[:3]
        assert i == pos and i < k < j
        pos = j
    assert pos**2 >= 2 * 1000**2
    return [
        tuple(F(x, 1000 if j < 3 else 10**9) for j, x in enumerate(row)) for row in rows
    ]


def comparisons(data, rows):
    u, v = data["coefficients"]
    for first, last, a, k, p, q, g, b, l in rows:
        assert 0 < a < 2 and -F(37, 10) < k < -3
        assert 0 < l < F(1, 5) and 0 < b < 3 and 0 < g < 11
        assert min(p, q) >= 0 and p + q < F(11, 10)
        c = g + (p * sum(data["laws"][0]) + q * sum(data["laws"][1])) / D
        assert 3700 < c < 4100
        f = [(p * x + q * y) / D for x, y in zip(u, v, strict=True)]
        f[0] -= V * g
        norm = sum(map(abs, f))
        curv = sum((2 * j + 1) * (j + 1) * abs(t) for j, t in enumerate(f))
        assert len(f) == K and norm < 13 and curv < 4400
        # sin and cos of double angles, with |s|<=1 and sqrt(2)<3/2.
        assert curv + 2 + F(3, 2) * abs((F(1, 2) + l) * a) + 3 * b + 4 * l < 4500
        assert 2 * abs(k) + norm + g * F(7, 3) + b < 50
    for z in data["coefficients"]:
        assert sum(map(abs, z)) < 22 * D
    # q = E[x^2]. For q >= 0.1992 and a violation, E[xt] > 0.182.
    target = F(173, 250)
    r = F(1992, 10000)
    assert V == F(692002, 10**6) and V > target
    assert F(7, 11) * r > F(182, 1000) * target
    assert F(18, 10000) + 3700 * (V - target) * F(182, 1000) > F(37, 10) * (F(1, 5) - r)
    # The extra scalar bound gives Q/L<0.47 if C/Q<=0.692004.
    v5 = F(692004, 10**6)
    assert (v5 - V) == F(2, 10**6)
    assert F("4.20") < F(".47") * (9 - 4000 * (v5 - V))
    slope = 4100 * (v5 - V) * F(".47")
    assert slope < 3 and slope * (F(1, 5) + F(1, 4)) < F(18, 10000)
    single = [F(c, D) for c in data["coefficients"][0]]
    single[0] -= 9
    assert sum((j + 1) * (2 * j + 1) * abs(x) for j, x in enumerate(single)) < 4500
    print(
        "Intervals, coefficients, derivative bounds and scalar implications passed.",
        flush=True,
    )


def charges(m, n):
    # Each pointwise check concerns the two stored polynomials.
    return F(4500 * 10, 8 * m * m) + F(50 * 10, 32 * n * n) + F(2, 10**6) + F(11, 10**6)


def report(m, n, grid):
    net = grid - charges(m, n)
    print(
        "Lower bounds in 10^-9 units. Grid",
        grid * 10**9 // 1,
        "after charges",
        net * 10**9 // 1,
        flush=True,
    )
    assert net > F(18, 10000)
