#!/usr/bin/env python3
"""Alternative cell calculation using Fourier series and integer arithmetic."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb

T = 10**60
ODD = range(1, 22, 2)


def check(x):
    if not x:
        raise ArithmeticError("cell comparison failed")


def arctan(k):
    # Alternating series, k >= 2.
    return sum((-1) ** i * (T // ((2 * i + 1) * k ** (2 * i + 1))) for i in range(110))


PI = 4 * (arctan(2) + arctan(3))


@lru_cache(None)
def cosine(p, q):
    p %= 2 * q
    if p > q:
        return cosine(2 * q - p, q)
    if 2 * p > q:
        return -cosine(q - p, q)
    if 2 * p == q:
        return 0
    term = total = T
    for i in range(1, 71):
        term = term * (p * PI) ** 2 // ((q * T) ** 2 * (2 * i - 1) * 2 * i)
        total += (-1) ** i * term
    return total


def sine(p, q):
    return cosine(q - 2 * p, 2 * q)


def longitude(q, budget, s, prefix):
    counts = prefix.copy()
    for j in range(4, q - 1):
        h = s * sine(2 * j + 1, 4 * q)
        n = (h + T // 2) // T
        check(abs(h - n * T) + s * 1200 < T // 2)
        counts.append(n)
    counts.append(budget - sum(counts))
    check(min(counts[4:]) >= 23 and min(counts) > 2 and max(counts) < 1024)
    return counts


@lru_cache(None)
def endpoint(q, j, n):
    # P_(2n) and its antiderivative in the angle variable at j*pi/(2q).
    a = comb(2 * n, n) ** 2
    u = a * T
    v = a * (j * PI // (2 * q))
    for k in range(1, n + 1):
        b = comb(2 * (n + k), n + k) * comb(2 * (n - k), n - k)
        u += 2 * b * cosine(k * j, q)
        v += b * sine(k * j, q) // k
    return u // (16**n), v // (16**n)


def evaluate(counts):
    q = len(counts)
    output = []
    for n, l in enumerate(ODD):
        R = S = 0
        for j, m in enumerate(counts):
            a, b = endpoint(q, j, n)
            c, d = endpoint(q, j, n + 1)
            e, f = endpoint(q, j + 1, n)
            g, h = endpoint(q, j + 1, n + 1)
            u = (c - a - g + e) // (2 * l + 1)
            v = l * (l + 1) * (f - b - h + d) // (2 * l + 1)
            x = cosine(2 * j + 1, 4 * q)
            y = sine(2 * j + 1, 4 * q) * m * sine(1, m) // PI
            R += x * u // T
            S += y * v // T
        check(max(abs(R), abs(S)) <= T)
        output.append((R, S))
    return output


def verify(q, s, N, bound, target):
    a = longitude(q, N, s, [7, 9, 15, 22])
    b = longitude(q, N, s, [8, 10, 17, 23])
    # A scalar longitude index up to 22 cannot survive both grids.
    for k in range(1, 23):
        check(all(k % n for n in a) or all(k % n for n in b))
    v = evaluate(a)
    w = evaluate(b)
    scores = [
        (2 * l + 1) * (F(x * r) + F(y * t, l * (l + 1))) / T**2
        for l, (x, y), (r, t) in zip(ODD, v, w, strict=True)
    ]
    lower = scores[0] - sum(map(abs, scores[1:])) - F(1, 10**40)
    check(lower > F(bound))
    radius = F(N * N, 10**20)
    ratio = (lower - radius) / (F(692319635, 10**9) + radius)
    check(ratio > F(target))
    if N == 77500:
        check(F(692329, 10**6) * ratio > 1)
    print(
        "Cells",
        N,
        "vector lower in 10^-15 units",
        lower * 10**15 // 1,
        "integer ratio lower in 10^-12 units",
        ratio * 10**12 // 1,
        flush=True,
    )


if __name__ == "__main__":
    verify(89, 353, 20000, "0.999947626", "1.44434387")
    verify(174, 700, 77500, "0.999986486", "1.4444")
