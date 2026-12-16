#!/usr/bin/env python3
"""Independent finite checks of the thermal response formulas.

Run python3 wilson_response_independent.py. Uses only the standard library.
The curl computation orthonormalizes weighted incidence columns twice
in real space, then forms the means and Wick covariances before looking
at any Fourier formula. The second check uses oscillator matrix elements.
These floating-point comparisons concern Gaussian formulas only.
"""

from itertools import combinations, product
from math import asinh, cosh, exp, expm1, fsum, pi, sin, sqrt, tanh


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def compare_weighted_curl(r, x, N=2):
    L = (r, N, N, N)
    sites = list(product(*(range(n) for n in L)))
    vol = len(sites)

    def shift(p, mu):
        q = list(p)
        q[mu] = (q[mu] + 1) % L[mu]
        return tuple(q)

    edges = {(p, m): [0.0] * (6 * vol) for p in sites for m in range(4)}
    spatial = [[] for j in range(r)]
    i = 0
    for p in sites:
        for m, n in combinations(range(4), 2):
            if m > 0:
                spatial[p[0]].append(i)
            for link, sign in [
                ((p, m), 1),
                ((shift(p, m), n), 1),
                ((p, n), -1),
                ((shift(p, n), m), -1),
            ]:
                edges[link][i] = sign * (sqrt(x) if m > 0 else 1.0)
            i += 1
    Q = []
    for col in edges.values():
        for _ in range(2):
            for u in Q:
                c = dot(col, u)
                if abs(c) > 1e-15:
                    col = [v - c * w for v, w in zip(col, u)]
        norm = sqrt(dot(col, col))
        if norm > 1e-8:
            Q.append([v / norm for v in col])
    if len(Q) != 3 * (vol - 1):
        raise ArithmeticError("real-space curl dimension")
    rows = list(zip(*Q))
    mean = 0.5 * sum(dot(rows[i], rows[i]) for i in spatial[0]) / x
    lag_values = [
        0.5
        * sum(dot(rows[i], rows[j]) ** 2 for i in spatial[0] for j in spatial[lag])
        / x**2
        for lag in range(r)
    ]
    pred = 0.0
    pc = [0.0] * r
    for p in product(range(N), repeat=3):
        if sum(p) == 0:
            continue
        E = 2 * asinh(sqrt(x * sum(sin(pi * k / N) ** 2 for k in p)))
        d = tanh(E / 2) / x
        n = 1 / expm1(r * E)
        pred += d * (1 + 2 * n)
        for lag in range(r):
            pc[lag] += 4 * d * d * n * (1 + n) * cosh((r / 2 - lag) * E) ** 2
    err = max(abs(mean - pred), *(abs(u - v) for u, v in zip(lag_values, pc)))
    if err >= 2e-10:
        raise ArithmeticError("Gaussian curl moments")
    return err


def compare_oscillator(E, x, r):
    d = tanh(E / 2) / x
    n = 1 / expm1(r * E)
    p = [-expm1(-r * E) * exp(-r * E * k) for k in range(220)]
    diag = fsum(w * d * d * (k - n) ** 2 for k, w in enumerate(p))
    off = fsum(
        0.5 * sqrt(w * u) * d * d * (k + 1) * (k + 2)
        for k, (w, u) in enumerate(zip(p, p[2:]))
    )
    exact = d * d * n * (1 + n)
    if abs(diag / exact - 1) >= 1e-12 or abs(off / exact - 1) >= 1e-12:
        raise ArithmeticError("oscillator weights")
    return abs(diag / (diag + off) - 0.5)


if __name__ == "__main__":
    print(
        "maximum real-space curl absolute error",
        max(compare_weighted_curl(r, x) for r, x in product((3, 4), (1 / 9, 0.5, 1.0))),
    )
    print(
        "maximum oscillator midpoint fraction error",
        max(
            compare_oscillator(y / r, x, r)
            for r, x, y in product((8, 24, 120), (0.01, 0.5, 1.0), (0.5, 1.0, 2.0, 5.0))
        ),
    )
