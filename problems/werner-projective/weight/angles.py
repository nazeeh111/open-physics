#!/usr/bin/env python3
"""Integer intervals for dyadic sines and cosines."""

from math import isqrt
from pathlib import Path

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
    need(type(n) == int and 2 <= n <= 32768 and n & (n - 1) == 0)
    c = [ONE, ZERO]
    while len(c) - 1 < n // 2:
        old = c + list(map(neg, c[-2::-1]))
        mid = [sqrtint(scale(add(ONE, x), 1, 2)) for x in old[1::2]]
        c = [v for p in zip(c, mid) for v in p] + [ZERO]
    c += list(map(neg, c[-2:0:-1]))
    c += list(map(neg, c))
    need(len(c) == 2 * n)
    return lambda k: c[k % (2 * n)], lambda k: c[(n // 2 - k) % (2 * n)]
