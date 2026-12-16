#!/usr/bin/env python3
"""Second evaluation of the degree-nine sign scores in Cartesian coordinates."""

import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import product as vertices
from math import comb, factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def need(ok):
    if not ok:
        raise ArithmeticError("Cartesian comparison failed")


# Fixed-point endpoints at a different precision.
Q = 10**38


def product(u, v):
    a, b = u
    c, d = v
    x = (a * c, a * d, b * c, b * d)
    return min(x) // Q, -(-max(x) // Q)


def plus(u, v):
    return u[0] + v[0], u[1] + v[1]


def times(u, a, b=1):
    l, r = sorted([a * u[0], a * u[1]])
    return l // b, -(-r // b)


def diff(u, v):
    return u[0] - v[1], u[1] - v[0]


Z = (0, 0)
ONE = (Q, Q)


def arctanpi():
    # Use pi/4 = atan(1/2)+atan(1/3), by the addition formula.
    s = Z
    for d in (2, 3):
        for k in range(80):
            s = plus(s, times(ONE, 4 * (-1) ** k, d ** (2 * k + 1) * (2 * k + 1)))
        s = plus(s, (0, 1))
    return s


PI = arctanpi()
INVERSE = (Q * Q // PI[1], -(-(Q * Q) // PI[0]))


def table(n):
    need(type(n) == int and 2 <= n <= 4096 and n & (n - 1) == 0)

    @lru_cache(None)
    def cos(j):
        if j > n // 2:
            return times(cos(n - j), -1)
        if j == 0:
            return ONE
        if j == n // 2:
            return Z
        a, b = plus(ONE, cos(j * 2))
        return isqrt(a * Q // 2), isqrt(b * Q // 2) + 1

    @lru_cache(None)
    def powers(j):
        sn = cos(abs(n // 2 - j))
        cs = cos(j)
        a, b = [ONE], [ONE]
        for _ in range(11):
            a.append(product(a[-1], sn))
            b.append(product(b[-1], cs))
        return a, b

    @lru_cache(None)
    def integral(p, q, j):
        # Integral of sin^p cos^q from 0 to j*pi/n.
        a, b = powers(j)
        if q:
            x = product(a[p + 1], b[q - 1])
            if q > 1:
                x = plus(x, times(integral(p, q - 2, j), q - 1))
            return times(x, 1, p + q)
        if p >= 2:
            return times(
                diff(times(integral(p - 2, 0, j), p - 1), product(a[p - 1], b[1])), 1, p
            )
        if p == 1:
            return diff(ONE, b[1])
        return times(PI, j, n)

    return integral


def independently(pairs, N, M):
    th = table(M)
    ph = table(N)
    leaves = []
    idx = {}
    for pair in pairs:
        need(len(pair) == 2)
        for side in pair:
            need(len(side) == N)
            keys = []
            for row in side:
                need(
                    len(row) % 2 == 0
                    and all(type(x) == int and 0 <= x <= M for x in row)
                )
                need(all(x < y for x, y in zip(row, row[1:])))
                keys.append(idx.setdefault(tuple(row), len(idx)))
            leaves.append(keys)

    @lru_cache(None)
    def polar(a, b):
        t = [th(a + 1, b, i) for i in range(M + 1)]
        vals = []
        for row in idx:
            y = times(t[-1], -1, 2)
            for k in range(0, len(row), 2):
                y = plus(y, diff(t[row[k + 1]], t[row[k]]))
            vals.append(y)
        return vals

    @lru_cache(None)
    def angular(a, b):
        t = [ph(b, a, j) for j in range(N + 1)]
        return [product(diff(z, y), INVERSE) for y, z in zip(t, t[1:])]

    dots = {}
    for n in range(1, 10, 2):
        s = [Z] * len(pairs)
        for a in range(n + 1):
            for b in range(n + 1 - a):
                c = n - a - b
                f = polar(a + b, c)
                angles = angular(a, b)
                m = []
                for side in leaves:
                    low = high = 0
                    for j, w in zip(side, angles):
                        l, r = product(f[j], w)
                        low += l
                        high += r
                    m.append((low, high))
                for i in range(len(s)):
                    term = times(
                        product(m[2 * i], m[2 * i + 1]), comb(n, a) * comb(n - a, b)
                    )
                    s[i] = plus(s[i], term)
        dots[n] = s
    # Three-term recurrence for the Legendre polynomial coefficients.
    p = [1]
    q = [0, 1]
    out = [[] for _ in pairs]
    for n in range(1, 10):
        if n % 2:
            for i, r in enumerate(out):
                z = Z
                for k in range(1, n + 1, 2):
                    z = plus(z, times(dots[k][i], (2 * n + 1) * q[k], factorial(n)))
                r.append(z)
        p, q = q, [((2 * n + 1) * x - n * n * y) for x, y in zip([0] + q, p + [0, 0])]
    return out


def polynomial(n):
    # Rodrigues formula in the standard monomial basis.
    return {
        n - 2 * j: F((-1) ** j * comb(n, j) * comb(2 * n - 2 * j, n), 2**n)
        for j in range(n // 2 + 1)
    }


def rank_and_filter():
    caps = [0, 34, 32, 27, 24]
    minima = [F(14, 11), F(5390, 4199), F(122472, 96577), F(450604, 351509)]
    for l, m, a, e in zip(
        (3, 5, 7, 9),
        minima,
        [174, 226, 268, 306],
        [34295, 32261, 27185, 24146],
        strict=True,
    ):
        u = polynomial(l)
        dim = 2 * l + 1
        values = []
        for h in range(2, 2 * l + 1, 2):
            v = polynomial(h)
            values.append(
                dim**2
                * sum(
                    x * y * z / (i + j + k + 1)
                    for i, x in u.items()
                    for j, y in u.items()
                    for k, z in v.items()
                )
            )
        need(min(values) == m)
        a, e = F(a, 100), F(e, 10**6)
        p0 = (m + e * dim * (1 + 1 / a)) / (3 * m)
        need(
            m * (p0**2 + (1 - p0) ** 2 / 2 - F(1, dim))
            > e * (1 + a + dim * p0 * (1 + 1 / a))
        )
        need(1 - (1 - e / 2) ** 2 > F(caps[l // 2], 1000))
    x = F("0.9999624")
    need(sum(c * x**j for j, c in polynomial(277).items()) < 0)
    return [F(i, 1000) for i in caps]


def compare(data):
    caps = rank_and_filter()
    levels = data["levels"]
    need(
        (data["graphN"], data["graphM"], data["N"], data["M"]) == (1024, 2048, 256, 512)
    )
    graphs = [[[[0, u] if u else [] for u in side] for side in pair] for pair in levels]
    pairs = data["profiles"]
    need(len(graphs) == 5 and len(pairs) == 24)
    table1 = independently(graphs, 1024, 2048)
    table2 = independently(pairs, 256, 512)
    tests = {(0, 1, 1): data["linear"]}
    for i, j, s, weights in data["tests"]:
        need((i, j, s) not in tests)
        tests[i, j, s] = weights
    need(len(tests) == 33)
    expected = [
        (140145, 119962),
        (545334835, 405428579),
        (1293452249, 938477100),
        (2319785518, 1628884238),
        (23028197300, 21853741815),
    ]
    for i, bound in enumerate(expected):
        results = [F(10), F(10)]
        for j, s in (
            [(1, 1)]
            if i == 0
            else [(j, s) for j in range(5) if j != i for s in (1, -1)]
        ):
            weights = tests[i, j, s]
            need(len(weights) == 29 and all(type(x) is int for x in weights))
            mass = sum(map(abs, weights))
            need(mass > 0)
            estimates = []
            for k, terms in enumerate(zip(*(table1 + table2))):
                a = Z
                for w, v in zip(weights, terms, strict=True):
                    a = plus(a, times(v, w))
                estimates.append(tuple(F(x, Q * mass) for x in a))
            smoothing = sum(
                max(map(abs, v)) * F(47 * (2 * k + 1) * (2 * k + 2), 2500000)
                for k, v in enumerate(estimates)
            )
            for bits in vertices((-1, 1), repeat=4):
                signs = list(bits)
                signs.insert(i, 1)
                z = sum(
                    min(r * x, r * y)
                    for r, (x, y) in zip(signs, estimates, strict=True)
                )
                h = 1 - caps[i] + s * signs[j] * caps[i]
                results[0] = min(results[0], z - F("0.692026") * h)
                results[1] = min(results[1], z - F(173, 250) * h - smoothing)
        scaled = tuple(x * 10**12 // 1 for x in results)
        need(all(x >= y > 0 for x, y in zip(scaled, bound)))
        print(
            "Cartesian degree",
            2 * i + 1,
            "vertex minima in units of 10^-12",
            *scaled,
            flush=True,
        )


if __name__ == "__main__":
    compare(json.loads((ROOT / "degree9.json").read_bytes()))
