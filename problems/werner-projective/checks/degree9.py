#!/usr/bin/env python3
"""Independent low-degree check. Python >= 3.10, standard library only."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial as fac, isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
U = 1 << 128
L = (1, 3, 5, 7, 9)


def need(b, reason="invalid certificate"):
    if not b:
        raise ValueError(reason)


# Intervals in units 1/U. The scale is unchanged by every operation.
def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def mul(x, y):
    a, b = x
    c, d = y
    t = (a * c, a * d, b * c, b * d)
    return min(t) // U, -(-max(t) // U)


def scale(x, n, d=1):
    need(d > 0)
    if n < 0:
        return scale(neg(x), -n, d)
    return x[0] * n // d, -(-x[1] * n // d)


def sqrtint(x):
    need(x[0] >= 0)
    return isqrt(x[0] * U), isqrt(x[1] * U) + 1


ZERO = (0, 0)
ONE = (U, U)


def atan(n):
    # First omitted term is below 1/U.
    t = ZERO
    for k in range(60):
        t = add(t, scale(ONE, (-1) ** k, (2 * k + 1) * n ** (2 * k + 1)))
    need(n**121 > U)
    return add(t, (-1, 1))


PI = sub(scale(atan(5), 16), scale(atan(239), 4))
INVPI = (U**2 // PI[1], -(-(U**2) // PI[0]))


def trigs(n):
    # Exact enclosure of cos(k*pi/n), for dyadic n.
    need(type(n) == int and 2 <= n <= 4096 and n & (n - 1) == 0)
    c = [ONE, ZERO]
    while len(c) - 1 < n // 2:
        old = c + list(map(neg, c[-2::-1]))
        mid = [sqrtint(scale(add(ONE, x), 1, 2)) for x in old[1::2]]
        c = [v for p in zip(c, mid) for v in p] + [ZERO]
    c += list(map(neg, c[-2:0:-1]))
    c += list(map(neg, c))
    need(len(c) == 2 * n)
    return lambda k: c[k % (2 * n)], lambda k: c[(n // 2 - k) % (2 * n)]


def primitive(l, m, n, cos, sin):
    # Laurent expansion of sin(theta)^(m+1) P_l^(m)(cos theta).
    coeff = defaultdict(F)
    for i in range((l - m) // 2 + 1):
        r = l - 2 * i - m
        c = F((-1) ** i * fac(2 * l - 2 * i), 2**l * fac(i) * fac(l - i) * fac(r))
        for a in range(m + 2):
            for b in range(r + 1):
                k = m + 1 + r - 2 * (a + b)
                if k >= 0:
                    coeff[k] += c * F(
                        (-1) ** (a + (m + 1) // 2) * comb(m + 1, a) * comb(r, b),
                        2 ** (m + 1 + r),
                    )
    need(m % 2 or not coeff[0])
    T = []
    for j in range(n + 1):
        y = ZERO
        for k, h in coeff.items():
            if not k:
                term = scale(PI, j, n)
            else:
                term = scale(sin(k * j) if m % 2 else sub(ONE, cos(k * j)), 2, k)
            y = add(y, scale(term, h.numerator, h.denominator))
        T.append(y)
    return T


def longitude(m, n, cos, sin):
    if m == 0:
        return [(scale(ONE, 1, n), ZERO)] * n
    step = scale(INVPI, 1, m)
    return [
        (
            mul(sub(sin((j + 1) * m), sin(j * m)), step),
            mul(sub(cos(j * m), cos((j + 1) * m)), step),
        )
        for j in range(n)
    ]


def project(pairs, N, M):
    # Meridians use the half-circle [0,pi), completed by antipodal signs.
    # A row lists endpoints of the disjoint positive polar intervals.
    y = trigs(N)
    z = trigs(M)
    rows = {}
    ids = []
    for pair in pairs:
        need(len(pair) == 2)
        for side in pair:
            need(len(side) == N)
            out = []
            for row in side:
                need(
                    len(row) % 2 == 0
                    and all(type(i) == int and 0 <= i <= M for i in row)
                )
                need(all(a < b for a, b in zip(row, row[1:])))
                t = tuple(row)
                out.append(rows.setdefault(t, len(rows)))
            ids.append(out)
    B = len(pairs)
    table = [[ZERO] * 5 for _ in range(B)]
    for m in range(10):
        factors = longitude(m, N, *y)
        for l in L:
            if l < m:
                continue
            prim = primitive(l, m, M, *z)
            base = scale(prim[-1], -1, 2)
            mer = []
            for row in rows:
                a, b = base
                for i, j in zip(row[::2], row[1::2]):
                    a += prim[j][0] - prim[i][1]
                    b += prim[j][1] - prim[i][0]
                mer.append((a, b))
            V = []
            for side in ids:
                x = w = ZERO
                for index, (co, si) in zip(side, factors):
                    x = add(x, mul(co, mer[index]))
                    if m:
                        w = add(w, mul(si, mer[index]))
                V.append((x, w))
            for i in range(B):
                (x, u), (q, v) = V[2 * i : 2 * i + 2]
                e = add(mul(x, q), mul(u, v))
                a = scale(
                    e, (1 if m == 0 else 2) * (2 * l + 1) * fac(l - m), fac(l + m)
                )
                table[i][l // 2] = add(table[i][l // 2], a)
    return table


def rank_caps():
    caps = [0, 34, 32, 27, 24]
    for l, a, e, h in zip(
        L[1:], [174, 226, 268, 306], [34295, 32261, 27185, 24146], caps[1:]
    ):
        a = F(a, 100)
        e = F(e, 10**6)
        d = 2 * l + 1
        g = min(
            F(
                d * d * fac(l + k) ** 2 * fac(2 * k) ** 2 * fac(2 * l - 2 * k),
                fac(l - k) ** 2 * fac(k) ** 4 * fac(2 * (l + k) + 1),
            )
            for k in range(1, l + 1)
        )
        A = 3 * g / 2
        B = -g - e * d * (1 + 1 / a)
        C = g * (F(1, 2) - F(1, d)) - e * (1 + a)
        need(4 * A * C > B * B and 0 < e < 1 and (1 - e / 2) ** 2 < 1 - F(h, 1000))
    return [F(h, 1000) for h in caps]


def root_bound(n, x):
    # t_j = j! b^j P_j(a/b)
    a, b = x.numerator, x.denominator
    u, v = 1, a
    for j in range(1, n):
        u, v = v, (2 * j + 1) * a * v - j * j * b * b * u
    need(v < 0, "root comparison failed")


def check(data, evaluator=project):
    caps = rank_caps()
    # A positive square of degree 552, concentrated at the largest
    # Legendre zero of order 277. Its first multiplier is this zero.
    root_bound(277, F(1249953, 1250000))
    first = [
        [[[0, u] if u else [] for u in side] for side in pair]
        for pair in data["levels"]
    ]
    other = data["profiles"]
    tab = evaluator(first, data["graphN"], data["graphM"]) + evaluator(
        other, data["N"], data["M"]
    )
    print(len(first), "polar graphs and", len(other), "general pairs")
    need(all(-U <= a <= b <= U and (b - a) * 10**25 < U for row in tab for a, b in row))
    tests = data["tests"] + [[0, 1, 1, data["linear"]]]
    expected = {
        (i, j, s) for i in range(1, 5) for j in range(5) if i != j for s in [-1, 1]
    }
    expected.add((0, 1, 1))
    margins = []
    for i, j, s, wt in tests:
        need((i, j, s) in expected)
        expected.remove((i, j, s))
        need(len(wt) == len(tab) and all(type(v) == int for v in wt))
        mass = sum(abs(w) for w in wt)
        need(mass > 0)
        coeff = []
        for layer in zip(*tab):
            lo = sum(min(a * w, b * w) for (a, b), w in zip(layer, wt))
            hi = sum(max(a * w, b * w) for (a, b), w in zip(layer, wt))
            coeff.append((F(lo, mass * U), F(hi, mass * U)))
        price = sum(
            F(l * (l + 1) * 47, 2500000) * max(abs(a), abs(b))
            for l, (a, b) in zip(L, coeff)
        )
        row = [L[i]]
        for visibility, fee in [(F(692026, 10**6), 0), (F(173, 250), price)]:
            d = caps[i]
            cost = F(0)
            for k, (a, b) in enumerate(coeff):
                if k == i:
                    continue
                ref = (s * visibility * d) if k == j else 0
                cost += max(abs(a - ref), abs(b - ref))
            gap = coeff[i][0] - cost - visibility * (1 - d) - fee
            need(gap > 0, ("unsuccessful comparison", L[i], L[j], s, gap))
            row.append(gap)
        margins.append(row)
    need(not expected)
    for l in L:
        rows = [r for r in margins if r[0] == l]
        print(
            "leading degree",
            l,
            "margins rounded down in units of 10^-12",
            min(r[1] for r in rows) * 10**12 // 1,
            min(r[2] for r in rows) * 10**12 // 1,
        )
    print(
        "PASS for 0.692026 on the sphere and 173/250 for the specified positive rules."
    )


if __name__ == "__main__":
    check(json.loads((ROOT / "degree9.json").read_text()))
