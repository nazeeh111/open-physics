#!/usr/bin/env python3
"""Integer and rational certificates for the rotational symmetry restriction."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import zip_longest
from math import factorial as fac, comb, lcm
from pathlib import Path
import json
from degree9 import need, trigs, PI, U

HERE = Path(__file__).resolve().parent
L = (1, 3, 5, 7, 9, 11)
LAM = [
    F(v, 10**8) for v in (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
]
D = F(33, 200)
N = 2048


def scale(a, c):
    return [x * c for x in a]


def add(a, b):
    return [x + y for x, y in zip_longest(a, b, fillvalue=F(0))]


def times(a, b):
    z = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i + j] += x * y
    return z


def bern(a, n):
    return [
        sum(a[j] * F(comb(i, j), comb(n, j)) for j in range(min(i + 1, len(a))))
        for i in range(n + 1)
    ]


def split(row):
    v = list(row)
    a = [v[0]]
    b = [v[-1]]
    while len(v) > 1:
        v = [(x + y) / 2 for x, y in zip(v, v[1:])]
        a.append(v[0])
        b.append(v[-1])
    return a, b[::-1]


def basis(m):
    # P_l^(m)(z) = z^((m+1) mod 2) p(z^2).
    pol = []
    diag = []
    for l, u in zip(L, LAM):
        if l < m:
            continue
        d = [
            F(
                (-1) ** i * fac(2 * l - 2 * i),
                2**l * fac(i) * fac(l - i) * fac(l - m - 2 * i),
            )
            for i in range((l - m) // 2 + 1)
        ]
        pol.append(d[::-1])
        diag.append(u * (2 * l + 1) * F(fac(l - m), fac(l + m)))
    return pol, diag


def integral(p, s, t):
    return sum(v * (t ** (i + 1) - s ** (i + 1)) / (i + 1) for i, v in enumerate(p))


def field():
    p, d = basis(0)
    b = []
    for r, v in zip(p, d):
        b = add(b, scale(r, v * integral(r, F(0), F(1)) / 2))
    g = bern(b, len(b) - 1)
    need(min(g) >= 1 and max(g) <= 3, "range for F/z")
    return b, integral(b, F(0), F(1)) / 2


def reciprocal(b):
    # If 1<=b<=3 then sum_{j<24}(1-b/2)^j/2 + 2^-24 >= 1/b.
    x = add([F(1)], scale(b, -F(1, 2)))
    r = []
    for _ in range(24):
        r = add([F(1, 2)], times(r, x) if r else [])
    r[0] += F(1, 2**24)
    return r


def gram_integrals(b):
    # Exact polynomial majorant of the reciprocal on each height bin.
    r = reciprocal(b)
    out = []
    for i in range(8):
        a, z = F(i * i, 64), F((i + 1) ** 2, 64)
        out.append([integral([F(0)] * k + r, a, z) / 2 for k in range(11)])
    return out


def matmul(a, b):
    return [[sum(x * y for x, y in zip(r, t)) for t in zip(*b)] for r in a]


def positive(a):
    for j, r in enumerate(a):
        need(r[j] > 0, "nonpositive pivot")
        for i in range(j + 1, len(a)):
            y = a[i][j] / r[j]
            for k in range(j + 1, len(a)):
                a[i][k] -= y * r[k]


def spectral(m, h, base, s):
    # Exact rational spectral upper bound. Remove the constant eigenvector
    # in the zonal case, where the required norm is 1-D.
    p, d = basis(m)
    n = len(p)
    C = [[c if i == j else F(0) for j in range(n)] for i, c in enumerate(d)]
    bound = F(1)
    if m == 0:
        w = [c * integral(r, F(0), F(1)) / 2 for r, c in zip(p, d)]
        C = [[t - v * u / s for t, u in zip(row, w)] for row, v in zip(C, w)]
        bound = 1 - D
    else:
        facs = [F((-1) ** i * comb(m // 2, i)) for i in range(m // 2 + 1)]
        p = [times(r, facs) for r in p]
    moments = [sum(v / k for v, k in zip(col, h, strict=True)) for col in zip(*base)]
    # Enclose the polynomial majorant matrix by a matrix at scale 10^30.
    # The diagonal addition dominates every entrywise floor error.
    scale = 10**30
    gram = []
    for i, r in enumerate(p):
        z = []
        for j, t in enumerate(p):
            u = sum(v * x for v, x in zip(times(r, t), moments))
            z.append(F((u * scale // 1) + n * (i == j), scale))
        gram.append(z)
    positive([row[:] for row in gram])
    M = matmul(matmul(gram, C), gram)
    for sign in (-1, 1):
        positive(
            [[bound * x + sign * y for x, y in zip(r, t)] for r, t in zip(gram, M)]
        )


def rectangle(rows, depth=0):
    if min(map(min, rows)) >= 0:
        return depth
    need(depth < 18, "kernel coefficient bound failed")
    halves = [split(row) for row in rows]
    return max(rectangle(list(zip(*(t[i] for t in halves))), depth + 1) for i in [0, 1])


def kernel(m):
    # Check (331/500)^2-K_m^2 >= 0 on the entire unit square.
    p, d = basis(m)
    z = [F((-1) ** j * comb(m, j)) for j in range(m + 1)]
    r = [[F(331, 500) ** 2 for _ in range(12)] for _ in range(12)]
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            v = bern(times(z, times(a, b)), 11)
            r = [
                [x - t * d[i] * d[j] * q for x, q in zip(row, v)]
                for row, t in zip(r, v)
            ]
    return rectangle(r)


def odds(b, s):
    # Weighted-variance improvement and the integral in the layer-cake bound.
    p = [bern(b, len(b) - 1)]
    for _ in range(9):
        p = [r for row in p for r in split(row)]
    active = F(0)
    for row in p:
        g = (1 + D) * min(row) - F(95, 100) * (2 - F(82, 100))
        need(g > 0)
        active += max(row) ** 2 / g
    price = D * active / (2 * len(p) * s)
    need(price <= 1, "weighted variance comparison")
    cs, _ = trigs(512)
    v = (
        sum(
            F(U + cs(j)[1], 2 * U) / (1 - F(82 * (j + 1), 100 * 512))
            for j in range(512)
        )
        / 512
    )
    need(2 * F(331, 500) * v < F(95, 100), "angular integral")
    print(
        "Variance ratio and angular integral, ceilings times 10^9",
        -(-price * 10**9 // 1),
        -(-v * 10**9 // 1),
    )
    for m in (7, 9, 11):
        print("order", m, "Bernstein depth", kernel(m), flush=True)


@lru_cache(None)
def waves():
    # Individual Fourier-energy increments of the interval sign.
    cs, _ = trigs(N)
    return [
        [
            -(-(4 * (U - cs(k * (N - j))[0]) * U * 10**15) // (PI[0] ** 2 * k * k))
            for k in range(1, 6)
        ]
        for j in range(N + 1)
    ]


def energy(h, slope, last):
    # Maximize the angular score at fixed latitude over 0<=s<=1.
    # Positive slopes permit replacing the mean by its magnitude.
    w = waves()
    need(all(type(y) is int and y > 0 for y in h) and h == sorted(h, reverse=True))
    need(len(h) == 5 and slope >= 0)
    q = slope.denominator * D.denominator * N * N
    a = int(q * (1 - D) / (N * N))
    b = int(q * slope / N)
    need(F(a * N * N, q) == 1 - D and F(b * N, q) == slope)
    p = 10**20
    count = N if last else N + 1
    top = max(
        (a * j * j + b * j) * p + sum(x * y for x, y in zip(w[j], h)) * q
        for j in range(count)
    )
    W = F(sum(h), 10**5)
    bound = F(top, p * q) + (2 + 4 * W) / (8 * N * N)
    if last:
        # On the final cell sin^2(x) <= x^2, with equality at zero.
        need((1 - D + 2 * W) / N < 2 * (1 - D) + slope)
        bound = max(bound, 1 - D + slope)
    return bound


def evens(data, b, s):
    edges = [F(x, 100) for x in (0, 54, 68, 79, 84, 100)]
    slopes = [F(0), F(17, 100)] + [D * (a + v) for a, v in zip(edges[2:], edges[3:])]
    need(len(data) == 4)
    data = data + [[[122800, 116800, 73200, 30400, 6700]] * 8]
    base = gram_integrals(b)
    spectral(0, [F(1)] * 8, base, s)
    for i, (rows, lo, hi, slope) in enumerate(
        zip(data, edges[:-1], edges[1:], slopes, strict=True)
    ):
        need(len(rows) == 8 and all(len(row) == 5 for row in rows))
        for k, h in enumerate(zip(*rows)):
            spectral(2 * (k + 1), [F(y, 10**5) for y in h], base, s)
        result = F(0)
        for j, h in enumerate(rows):
            mass = integral(b, F(j * j, 64), F((j + 1) ** 2, 64)) / (2 * s)
            result += mass * energy(h, slope, i == 4)
        result += max(D * u * u - slope * u for u in [lo, hi])
        print(
            "interval",
            lo,
            hi,
            "upper times 10^9, rounded up",
            -(-result * 10**9 // 1),
            flush=True,
        )
        need(result <= 1, "half-turn comparison")


if __name__ == "__main__":
    b, s = field()
    print("Hemisphere score", s, flush=True)
    need(s < F(691990, 10**6))
    odds(b, s)
    evens(json.loads((HERE / "rotations.json").read_bytes()), b, s)
    print("Half-turn and large odd orders checked.")
