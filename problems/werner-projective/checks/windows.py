#!/usr/bin/env python3
"""Local laws with specified intervals of absolute dot products omitted."""

from fractions import Fraction as F
from math import isqrt, lcm, comb
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
import tempfile
import os
import json

from check import S, build, moments, require, filter_scores, fmt

ROOT = Path(__file__).resolve().parent
V = F(173, 250)


def scale(p, c):
    return [c * x for x in p]


def times(a, b):
    z = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i + j] += x * y
    return z


def interval(d):
    a, b = d["range"]
    require(type(a) == type(b) == str)
    a, b = F(a), F(b)
    require(0 <= a < b <= 1)
    return a, b


def integral(p, a, b):
    def value(t):
        y = F(0)
        for i in reversed(range(len(p))):
            y = t * (y + p[i] / (i + 1))
        return y

    return value(b) - value(a)


# Range in hundredths. The remaining columns give the displayed
# lower first moment, upper cost, upper bump and lower positive weight.
LIMITS = {
    (0, 40): (6920501082, 215236, 36210491, 643),
    (65, 86): (6920486653, 47539, 19247144, 2220),
    (70, 89): (6920410849, 166836, 20386337, 995),
    (86, 97): (6920457225, 42426, 19917959, 2030),
    (97, 100): (6920247035, 25380, 56009164, 384),
}


def peak(c, steps=4):
    # De Casteljau subdivision at the midpoint.
    if steps == 0:
        return max(c)
    a, b = [c[0]], [c[-1]]
    while len(c) > 1:
        c = [(x + y) / 2 for x, y in zip(c, c[1:])]
        a.append(c[0])
        b.append(c[-1])
    return max(peak(a, steps - 1), peak(b[::-1], steps - 1))


def polynomial(a, b, prices):
    require(
        len(prices) == 9
        and all(type(t) is int and t >= 0 for t in prices)
        and sum(prices) > 0
    )
    x = [-a / (b - a), 1 / (b - a)] if a else [F(0), F(0), 1 / (b * b)]
    y = scale(x, -1)
    y[0] += 1
    total = []
    deg = 8 + 4 * (a > 0) + 4 * (b < 1)
    coeff = [F(0)] * (deg + 1)
    for j, c in enumerate(prices):
        p = [F(0), F(1)]
        for _ in range(j + 4 * (a > 0)):
            p = times(p, x)
        for _ in range(8 - j + 4 * (b < 1)):
            p = times(p, y)
        norm = 3 * integral([F(0)] + p, a, b)
        require(norm > 0)
        i = j + 4 * (a > 0)
        coeff[i] = c / (10**16 * norm * comb(deg, i))
        if not total:
            total = [F(0)] * len(p)
        total = [s + t * c / (10**16 * norm) for s, t in zip(total, p, strict=True)]
    _, _, bound, _ = LIMITS[a * 100, b * 100]
    require(peak(coeff) <= F(bound, 10**10), "bump bound")
    return total


def exact(a, b):
    q, r = divmod(a, b)
    require(r == 0, "nonintegral recurrence")
    return q


def endpoints(t, L, D):
    x = t.numerator
    y = t.denominator
    z = [D, exact(D * x, y)]
    for i in range(2, L + 1):
        z.append(exact((2 * i - 1) * x * z[-1] - (i - 1) * y * z[-2], i * y))
    return z


def project(p, a, b, K):
    # Moment rows for P_i(t) t^j, integrated over [a,b].
    n = 2 * K - 1 + len(p)
    D = (2 * lcm(a.denominator, b.denominator)) ** n * lcm(*range(1, n + 1))
    z = [u - v for u, v in zip(endpoints(b, n, D), endpoints(a, n, D))]
    q = [z[1]] + [exact(z[i + 1] - z[i - 1], 2 * i + 1) for i in range(1, n)]
    d = lcm(*(x.denominator for x in p))
    acc = [0] * K
    for k, x in enumerate(p):
        c = exact(d * x.numerator, x.denominator)
        for j in range(K):
            acc[j] += c * q[2 * j + 1]
        if k + 1 < len(p):
            q = [
                exact((i + 1) * q[i + 1] + i * q[i - 1], 2 * i + 1)
                for i in range(len(q) - 1)
            ]
    return [F((4 * j + 3) * x, d * D) for j, x in enumerate(acc)]


def laplace(p):
    q = [F(0)] * len(p)
    for i, x in enumerate(p):
        q[i] += i * (i + 1) * x
        if i >= 2:
            q[i - 2] -= i * (i - 1) * x
    return q


def sqrt_upper(q):
    require(q >= 0)
    return F(isqrt((q.numerator * 10**60) // q.denominator) + 1, 10**30)


def expansion(d):
    a, b = interval(d)
    K = d["K"]
    p = polynomial(a, b, d["prices"])
    count = max(K, 384)
    x = project(p, a, b, count)
    require(x[0] == F(sum(d["prices"]), 10**16))
    v = laplace(laplace(p))
    rem = integral(times(v, v), a, b) - sum(
        (t * (2 * j + 1) ** 2 * (2 * j + 2) ** 2) ** 2 / (4 * j + 3)
        for j, t in enumerate(x)
    )
    return x[:K], sum(map(abs, x[K:])) + sqrt_upper(rem) / (2 * count) ** 3


@lru_cache(None)
def filt(K):
    return filter_scores(K)


def run(name, d):
    K = d["K"]
    w = d["weights"]
    require(
        type(K) == int and 1 <= K <= 1536 and all(type(v) is int and v > 0 for v in w)
    )
    require(len(w) == len(d["heights"]) and type(d["H"]) == int)
    print("Range", d["range"], "pairs", len(w), "K", K, flush=True)
    x, tail = expansion(d)
    print("Correction tail <=", fmt(tail, True), flush=True)
    tab = moments(name, d["H"], K, d["heights"])
    total, g = filt(K)
    z = [
        F(sum(a * t[0] for a, t in zip(w, col)) * y, total * S * S * sum(w)) + q
        for col, y, q in zip(zip(*tab), g, x, strict=True)
    ]
    delta = F(K, 2**40)
    tau = delta * (2 + delta)
    high = sum(map(abs, z[1:])) + tail
    law = (z[0] - tau) / (1 + F(9, 5) * (high + tau))
    print(
        "first >=",
        fmt(z[0]),
        "higher <=",
        fmt(high, True),
        "model >=",
        fmt(law),
        flush=True,
    )
    a, b = interval(d)
    u, e, m, p = LIMITS[100 * a, 100 * b]
    u, e, m = [F(k, 10**10) for k in (u, e, m)]
    require(z[0] >= u and high <= e, "tabulated comparison")
    cost = 1 + F(9, 5) * (e + tau)
    require(law >= (u - tau) / cost > F("0.692020"), "model comparison")
    mass = (u - tau - V * cost) / m
    require(mass > F(p, 10**5), "positive grouped mass")
    print("Positive grouped mass >", fmt(mass, digits=8), flush=True)
    return law


if __name__ == "__main__":
    blob = (ROOT / "windows.json").read_bytes()
    print("windows.json", sha256(blob).hexdigest(), flush=True)
    data = json.loads(blob)
    require([tuple(100 * x for x in interval(d)) for d in data] == list(LIMITS))
    fd, name = tempfile.mkstemp(prefix="windows-")
    os.close(fd)
    try:
        build(name)
        for entry in data:
            run(name, entry)
    finally:
        Path(name).unlink(missing_ok=True)
