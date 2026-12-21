"""Rational inputs, mean estimates and interpolation for the direct Fourier calculation."""

from grid import N, ux, uy
from math import isqrt
from fractions import Fraction as F
from pathlib import Path
import sys

P = 1 << 60
T = 1 << 16


def root(a):
    return isqrt(a.numerator * P * P // a.denominator)


def ratio(j):
    return F(2 * j + 1, 2 * N - 2 * j - 1)


def info(r):
    v = r * r
    j = int(N * v / (1 + v) + F(1, 2))
    assert (not j or ratio(j - 1) <= v) and (j == N or ratio(j) >= v)
    return [j, root(ratio(j - 1) / v) if j else 0, root(v / ratio(j)) if j < N else 0]


def get(M, K, W):
    for i in range(1, M + 1):
        r = F(i, M)
        b = max(F(1, 2), (2 * W - r - 1 / r) / (2 * W + r + 1 / r))
        yield r, b, info(b * r), info(r / b)


def mean(j):
    return sum((F(349, 1000) if u == 0 else F(1, 24 * u)) for u in (j, N - j))


def discr(r, j):
    a = N * r * r / (1 + r * r)
    assert max(j, a) > 0
    return a if j == 0 else (a - j) ** 2 / (2 * max(j, a))


def wroot(n=16384):
    h = 4
    x = y = 0
    Q = 1 << 160
    while h < n:
        lo = isqrt((Q + x) * (Q // 2))
        hi = 1 + isqrt((Q + y) * (Q // 2))
        a = isqrt((Q - y) * (Q // 2))
        b = 1 + isqrt((Q - x) * (Q // 2))
        x, y = lo, hi
        h *= 2
    assert h == n and x * P // Q == y * P // Q and a * P // Q == b * P // Q
    return x * P // Q, a * P // Q


def inputs(M, K, W):
    print(K, M, int(ux * P), int(uy * P), *wroot())
    for j in range(1, N):
        print(root(ratio(j - 1) / ratio(j)))
    for r, b, lo, hi in get(M, K, W):
        print(*lo, *hi, int(b * P))


M, K, W = 1240, 6460, 975


def certify(lines):
    bmax = F(W - 1, W + 1)
    tail = 4 * (1 + F(N, K + 1)) * bmax ** (K + 1) / ((K + 1) * (1 - bmax))
    assert tail < F(1, 200000)
    H = 1 << 14
    budget = F()
    for _ in range(14):
        budget = 2 * (1 + F(5 * H, P)) * budget + 5 * H // 4 + 2
    assert budget * T / P < F(1, 50000)
    assert F(55 * N * T * K, P) + F(1, 50000) + F(1, 200000) < F(2, 1000)
    limits = [
        (F(".016"), F(".890")),
        (F(".022"), F(".765")),
        (F(".090"), F(".735")),
        (F(1), F(".715")),
    ]
    caps = F(".715")
    previous = caps
    delta = jump = F(0)
    for a, q in reversed(limits[:-1]):
        delta += (q - previous) * 2 * a * a / (1 + a * a)
        jump += (q - previous) * 2 * a / (1 + a * a)
        previous = q
    assert delta < F(".00042") and jump < F(".009")
    results = []
    for t, line in zip(get(M, K, W), lines, strict=True):
        r, b, lo, hi = t
        assert b <= bmax
        ca = mean(lo[0]) - discr(b * r, lo[0])
        cb = mean(hi[0]) - discr(r / b, hi[0])
        base = (ca + cb) / 2 + F(N, 2) * ((1 / b - b) / (r + 1 / r)) ** 2
        v, dd, sz = map(int, line.split())
        assert 0 <= v <= sz + T and sz <= P // 4 and dd >= 0
        angular = F(dd * T, P) * 5 / (16384**2)
        results.append(F(v * T, P) + angular + base + F(2, 1000))
    best = [F(-1000)] * 4
    for i in range(M):
        if i == 0:
            val = results[0] + F(N, M * M)
        else:
            gap = F(N, 2 * M * M) * F((i + 1) ** 2, i * i)
            val = max(results[i - 1], results[i]) + gap
        j = next(k for k, (d, b) in enumerate(limits) if F(i + 1, M) <= d)
        best[j] = max(best[j], val)
        assert val < limits[j][1], ("cap", i, j, val)
    assert all(
        x < F(bound, 100000)
        for x, bound in zip(best, [88155, 75962, 73408, 71226], strict=True)
    )
    print("Complex strip upper bounds", *[round(float(x), 8) for x in best])


if __name__ == "__main__":
    if len(sys.argv) == 1:
        inputs(M, K, W)
    else:
        certify(Path(sys.argv[1]).read_text().splitlines())
