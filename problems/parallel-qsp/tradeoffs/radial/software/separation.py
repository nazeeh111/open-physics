"""Exact checks of interpolation, label slack and localization. Standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random

cases = Counter()


def check(x):
    if not x:
        raise ArithmeticError("finite control failed")


def interpolation():
    # Diagram with B=[-3/5,3/5]. Bound the squared maximum
    # of |x(x^2-r^2)| on B at x^2=r^2/3.
    r = F(3, 5)
    maximum_squared = 4 * r**6 / 27
    check(maximum_squared == F(18, 125) ** 2 / 3)
    check(maximum_squared < F(1, 5) ** 2 < (1 - r**2) ** 2)
    check(1 - r**2 == F(16, 25))
    for n in range(4, 15):
        for asym in (0, 1, 2):
            nodes = [2 * i - n + asym for i in range(n + 1)]
            E = n + asym + 3
            for m in range(2, min(8, n + 1) + 1):

                def vand(b):
                    return prod(y - x for x, y in combinations(b, 2))

                b = max(combinations(nodes, m), key=vand)

                def D(t, b=b):
                    return prod(t - x for x in b)

                low = min(abs(prod(a - x for x in b if x != a)) for a in b)
                high = max(abs(D(t)) for t in nodes)
                check(high <= 2 * E * low)
                R = max(abs(x) for x in nodes)
                for e in (-E, E):
                    check(E ** (m - 1) * (E - R) * low <= m * R ** (m - 1) * abs(D(e)))
                    if E ** (m - 1) * (E - R) > 2 * E * m * R ** (m - 1):
                        check(abs(D(e)) > high)
                    cases["Fekete endpoint inequalities"] += 1
                for y in nodes:
                    for i in range(m):
                        check(abs(vand(b[:i] + (y,) + b[i + 1 :])) <= vand(b))
                        cases["single replacements"] += 1
    for E in (10, 31, 128, 512):
        for gap in range(1, E):
            m = 2
            while E ** (m - 1) * gap <= 2 * E * m * (E - gap) ** (m - 1):
                m *= 2
            check(m < 2**18)
            cases["geometric thresholds"] += 1


def slack():
    rng = Random(3076)
    for l in list(range(50, 130)) + [256, 511, 1024, 2049]:
        for _ in range(80):
            den = rng.choice((47, 59, 101, 196))
            a = [rng.randrange(l) for _ in range(6)]
            w = [rng.randint(0, 20) for _ in a]
            w[0] += rng.choice((0, 600, 8000))
            S = sum(w)
            check(S)
            hits = []
            for j in range((l + 3) // 4, l // 2 + 1):
                numerator = sum(v * (c - l * (j <= c)) for c, v in zip(a, w))
                residue = sum(v * ((j - 1 - c) % l) for c, v in zip(a, w))
                check(residue == (j - 1) * S - numerator)
                loss = (j - 1) * S - max(numerator, 0)
                check(loss >= 0)
                if loss * den < l * S:
                    hits.append(j)
                    check(
                        4
                        * sum(v for c, v in zip(a, w) if 0 <= (j - 1 - c) * den < 4 * l)
                        > 3 * S
                    )
                cases["mixture labels"] += 1
            check(len(hits) * den <= 2 * l + den)
            if hits:
                check((max(hits) - min(hits)) * den < 2 * l)


def localization():
    # Real roots of (x-1)^m (x+R)^N with |L|>4BM.
    B = 100000
    for m in (4, 16, 36, 144, 1440):
        for R in (10**7, 10**10, 10**15):
            for c in (6, 10, 50, 100):
                N = m * c * B * R
                M = 1 + F(m, 4) + F(N, (1 + R) ** 2)
                L = F(N, R)
                check(L > 4 * B * M)
                r = B * M / L
                Tstar = (-R - 1 + r) / r
                check(Tstar < -4)
                check(1 + F(m, 4) + N / (1 + abs(Tstar)) ** 2 <= M)
                check(-N / Tstar <= B * M)
                for k in (2, 4):
                    for a in range(max(0, m // k - 1), m // k + 2):
                        b = (N + m) // k - a
                        x = F(b - a * R, a + b)
                        check(1 - 2 * r < x <= 1)
                        check(b * (1 - x) == a * (x + R))
                        check(F(b, R) >= L / (2 * k))
                        cases["localized stationary points"] += 1


if __name__ == "__main__":
    interpolation()
    slack()
    localization()
    for key, num in sorted(cases.items()):
        print(key, num)
