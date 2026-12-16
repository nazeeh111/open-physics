#!/usr/bin/env python3
"""Certify two finite matrices by integrating a degree-21 kernel over cells.

With indices, also enclose a real matrix entry and exhibit a valid integer
approximation at scale 10^20. Indices count from zero.
"""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, lcm
from pathlib import Path

from axes import RHO, ROOT70, C, need
from witness import ONE, PI, Q, add, axis_moment, direction, exact, neg, scale, times

CONFIG = {20000: (89, 353), 77500: (174, 700)}
CAP = F("0.692319635")
D = 10**20
ZERO = (0, 0)


def inverse(v):
    need(v[0] > 0)
    return Q**2 // v[1], -(-(Q**2) // v[0])


@lru_cache(None)
def trig(a):
    x = a % 2
    return direction(x.numerator, x.denominator)


def count(total, side):
    q, scale0 = CONFIG[total]
    result = [8, 10, 17, 23] if side else [7, 9, 15, 22]
    for j in range(4, q - 1):
        h = F(2 * j + 1, 4 * q)
        v = scale(trig(h)[1], scale0)
        a, b = [(x + Q // 2) // Q for x in v]
        need(a == b and a >= 23)
        result.append(a)
    result.append(total - sum(result))
    need(result[-1] >= 23)
    return result


@lru_cache(None)
def sinc(x):
    return (
        ONE
        if x == 0
        else times(trig(x)[1], inverse(scale(PI, x.numerator, x.denominator)))
    )


@lru_cache(None)
def band(q, j):
    # All polar integrals of sin(theta)^(m+1) P_l^(m)(cos(theta)).
    def powers(v):
        p = [ONE]
        for _ in range(22):
            p.append(times(v, p[-1]))
        return p

    def edge(t):
        c, s = trig(t)
        return powers(c), powers(s)

    start = edge(F(j, 2 * q))
    end = edge(F(j + 1, 2 * q))

    def diff(a, b):
        return add(times(end[0][b], end[1][a]), neg(times(start[0][b], start[1][a])))

    @lru_cache(None)
    def base(a, b):
        if a == 0:
            if b == 0:
                return scale(PI, 1, 2 * q)
            need(b >= 2)
            return scale(add(diff(1, b - 1), scale(base(0, b - 2), b - 1)), 1, b)
        val = neg(diff(a - 1, b + 1))
        if a > 1:
            val = add(val, scale(base(a - 2, b), a - 1))
        return scale(val, 1, a + b)

    @lru_cache(None)
    def integral(l, m):
        v = ZERO
        for i in range((l - m) // 2 + 1):
            n = l - 2 * i
            c = (
                (-1) ** i
                * comb(l, i)
                * comb(2 * l - 2 * i, l)
                * (factorial(n) // factorial(n - m))
            )
            v = add(v, scale(base(m + 1, n - m), c))
        return scale(v, 1, 2**l)

    return integral


def projection(q, counts):
    v = [ZERO] * 11
    w = [ZERO] * 11
    for j, n in enumerate(counts):
        c, s = trig(F(2 * j + 1, 4 * q))
        t = times(s, sinc(F(1, n)))
        I = band(q, j)
        for h, l in enumerate(range(1, 22, 2)):
            v[h] = add(v[h], times(c, I(l, 0)))
            w[h] = add(w[h], times(t, I(l, 1)))
    return list(zip(v, w))


def compare(n):
    q, _ = CONFIG[n]
    a, b = (count(n, s) for s in (0, 1))
    need(all(lcm(x, y) > 22 for x in set(a) for y in set(b)))
    u, v = projection(q, a), projection(q, b)

    def value(l, h, g):
        return scale(
            add(times(h[0], g[0]), scale(times(h[1], g[1]), 1, l * (l + 1))), 2 * l + 1
        )

    scores = [value(l, x, y) for l, x, y in zip(range(1, 22, 2), u, v, strict=True)]
    tail = sum(max(abs(z) for z in row) for row in scores[1:])
    first = F(scores[0][0], Q)
    bound = first - F(tail, Q)
    lo = F("0.999947626" if n == 20000 else "0.999986486")
    need(bound > lo)
    loss = F(n * n, D)
    ratio = (lo - loss) / (CAP + loss)
    need(ratio > F("1.44434387" if n == 20000 else "1.4444"))
    if n == 77500:
        need(F("0.692329") * (lo - loss) > CAP + loss)
    print(
        "Cells",
        n,
        "first and tail in 10^-15 units",
        first * 10**15 // 1,
        -(-tail * 10**15 // Q),
        flush=True,
    )
    print("Finite ratio lower in units of 10^-12", ratio * 10**12 // 1)
    return a, b


def address(index, counts):
    q = len(counts)
    for j, n in enumerate(counts):
        if index < n:
            c, s = trig(F(2 * j + 1, 4 * q))
            t = F(2 * index, n)
            u, v = trig(t)
            return j, n, t, (times(u, s), times(v, s), c)
        index -= n
    raise ValueError("out of range")


def entry(i, j, a, b):
    q = len(a)
    r, m, u, x = address(i, a)
    s, n, v, y = address(j, b)
    U, V = band(q, r), band(q, s)
    data = json.loads(Path(__file__).resolve().with_name("axes.json").read_bytes())
    beta = RHO + (1 - RHO) * axis_moment(data["coefficients"]) / ROOT70**2
    factors = [F(1)] + [c / beta for c in C]
    ang = [
        times(trig(h * (u - v))[0], times(sinc(F(h, m)), sinc(F(h, n))))
        for h in range(22)
    ]
    score = ZERO
    for l, c in zip(range(1, 22, 2), factors, strict=True):
        z = ZERO
        for k in range(l + 1):
            d = (1 + int(k > 0)) * factorial(l - k)
            h = times(ang[k], times(U(l, k), V(l, k)))
            z = add(z, scale(h, d, factorial(l + k)))
        score = add(score, times(z, exact((2 * l + 1) * c)))
    value = scale(score, 1, m * n)
    approx = (D * sum(value) + Q) // (2 * Q)
    need(approx * Q - Q <= D * value[0] <= D * value[1] <= approx * Q + Q)
    for p in (x, y):
        norm = ZERO
        for w in p:
            norm = add(norm, times(w, w))
        need(norm[0] <= Q <= norm[1] and norm[1] - norm[0] < Q // 10**35)
    return x, y, value, approx


def verify():
    for n in CONFIG:
        a, b = compare(n)
        for i, j in [(0, 0), (0, n - 1), (n // 3, 2 * n // 3), (n - 1, n - 1)]:
            x, y, p, z = entry(i, j, a, b)
            need((y, x, p, z) == entry(j, i, b, a))
    print(
        "Entry checks passed. The sign bounds use the angular theorem and its cited estimates."
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--size", choices=list(CONFIG), type=int, default=77500)
    ap.add_argument("indices", nargs="*", type=int)
    args = ap.parse_args()
    if not args.indices:
        verify()
    else:
        if len(args.indices) != 2 or not all(0 <= i < args.size for i in args.indices):
            ap.error("Give a pair of indices in the selected matrix.")
        x, y, z, m = entry(*args.indices, *[count(args.size, r) for r in (0, 1)])
        for label, p in [("Alice", x), ("Bob", y), ("entry", [z])]:
            print(
                label,
                "in units of 10^-30",
                [(a * 10**30 // Q, -(-b * 10**30 // Q)) for a, b in p],
            )
        print("Integer entry at scale 10^20", m)
