#!/usr/bin/env python3
"""A second matrix proof by exact scores and integer Gram factorization."""

from fractions import Fraction as F
from math import isqrt, lcm
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
limits = {
    "M97": (1392129, F("2000019.04670521"), F("2000019.04670537")),
    "M81x321": (320975385, F("461802238.550103"), F("461802238.550134")),
}
# matrices.py checks the original hashes separately.
obj = json.loads(Path(__file__).resolve().with_name("matrices.json").read_bytes())
assert obj.keys() == limits.keys()
for name, data in obj.items():
    A = data["M"]
    a = data["a"]
    assert all(type(x) is int for row in A for x in row)
    assert len(a) == len(A) and set(a) == {-1, 1}
    assert all(len(row) == len(A[0]) for row in A)
    assert len(data["x"]) == len(A) == len(data["p"]) and len(data["y"]) == len(
        A[0]
    ) == len(data["q"])
    assert all(type(x) is int and x > 0 for x in data["p"] + data["q"])
    base = sum(
        abs(sum(a[i] * A[i][j] for i in range(len(A)))) for j in range(len(A[0]))
    )
    t = 10**11

    def lift(point):
        u, v, r = point
        assert type(u) == type(v) == type(r) == int and abs(r) == 1
        q = t * t + u * u + v * v
        V = [u * 2 * t, v * 2 * t, (2 * t * t - q) * r]
        assert sum(y * y for y in V) == q * q
        return V, q

    X, Y = [[lift(w) for w in data[key]] for key in ("x", "y")]
    vx = lcm(*[d for p, d in X])
    vy = lcm(*[d for p, d in Y])
    score = 0
    for i, (x, d) in enumerate(X):
        full = 0
        for j, (y, e) in enumerate(Y):
            full += sum(r * s for r, s in zip(x, y)) * A[i][j] * (vy // e)
        score += (vx // d) * full
    Q = F(score, vx * vy)
    # Work directly with the integer reciprocal upper endpoints of column prices.
    # Build a smaller PSD matrix by rounding each reciprocal up instead of each entry.
    p = data["p"]
    q = data["q"]
    D = 10**10
    # Work in units 10^-30 for the matrix with scaled prices. Factor L has units 10^-15.
    R = 10**30
    c = [-(-(D * D * R) // v) for v in q]
    n = len(p)
    H = [
        [
            int(i == j) * R * p[i] - sum(x * y * z for x, y, z in zip(a, b, c))
            for j, b in enumerate(A)
        ]
        for i, a in enumerate(A)
    ]
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        diag = H[i][i] - sum(v * v for v in G[i]) - 2 * R
        assert diag > 0
        G[i][i] = isqrt(diag)
        for j in range(i + 1, n):
            G[j][i] = (H[i][j] - sum(G[i][k] * G[j][k] for k in range(i))) // G[i][i]
    for i in range(n):
        diag = H[i][i] - sum(v * v for v in G[i])
        assert diag >= sum(
            abs(H[i][j] - sum(x * y for x, y in zip(G[i], G[j])))
            for j in range(n)
            if i != j
        )
    top = F(sum(p + q), 2 * D)
    c0, lo, hi = limits[name]
    assert c0 == base and lo < Q < top < hi and 173 * top < base * 250
    if name == "M97":
        assert sum(p + q) * 10**13 < 14366621532239 * 2 * D * base
    else:
        assert Q * 10**13 > 14387465834805 * base
        assert sum(p + q) * 10**13 < 14387465834807 * 2 * D * base
    print(
        name,
        "C0",
        base,
        "Q lower *1e12",
        int(Q * 10**12),
        "Q upper *1e12",
        -(-top * 10**12 // 1),
        "ratio lower and upper 1e13",
        int(Q * 10**13 / base),
        -(-top * 10**13 // base),
        "Gram proof passed",
        flush=True,
    )
