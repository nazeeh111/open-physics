"""An independent test of the higher-degree losses by polynomial majorization."""

from math import comb, isqrt
from fractions import Fraction as F


def integrate_square(l):
    # Expand the product of the two Legendre functions in ordinary powers.
    # Reading off the coordinates in the Legendre basis gives the Gaunt numbers.
    rows = [[F(1)], [F(), F(1)]]
    for n in range(1, 2 * l):
        a = [-(n * x) / (n + 1) for x in rows[-2]] + [F(), F()]
        for k, x in enumerate(rows[-1]):
            a[k + 1] += F(2 * n + 1, n + 1) * x
        rows.append(a)
    prod = [F()] * (2 * l + 1)
    for i, x in enumerate(rows[l]):
        for j, y in enumerate(rows[l]):
            prod[i + j] += x * y
    gammas = []
    for k in range(2 * l, 0, -2):
        c = prod[k] / rows[k][k]
        gammas.append((2 * l + 1) ** 2 * c / (2 * k + 1))
        for i, t in enumerate(rows[k]):
            prod[i] -= c * t
    assert all(v > 0 for v in gammas) and prod[0] == F(1, 2 * l + 1)
    return min(gammas)


def coefficients(s):
    # Values at j/4 to coefficients in the degree-four Bernstein basis.
    diff = list(s)
    out = [F()] * 5
    term = [F(1)]
    for i in range(5):
        for j, u in enumerate(term):
            out[j] += diff[0] * u
        diff = [b - a for a, b in zip(diff, diff[1:])]
        v = [F()] * (len(term) + 1)
        for j, u in enumerate(term):
            v[j] -= F(i, i + 1) * u
            v[j + 1] += F(4, i + 1) * u
        term = v
    return [
        sum(out[j] * F(comb(i, j), comb(4, j)) for j in range(i + 1)) for i in range(5)
    ]


def check():
    bands = [
        (3, 8, 332, 1144),
        (5, 15, 322, 1111),
        (7, 25, 261, 913),
        (9, 45, 225, 793),
        (11, 70, 190, 677),
        (13, 95, 164, 586),
        (15, 130, 141, 508),
    ]
    for l, a, x, y in bands:
        d = 2 * l + 1
        D = F(11, 4)
        E = F(18, 10**5)
        u0 = F(a, 10**6)
        e = F(25 if l < 7 else 280, 100000)
        assert F(121 + 105, 10**6) * F(51, 50) <= F(25, 100000)
        assert F(121 + 750, 10**6) + F(11, 100000) * F(51, 50) * F(163, 10) <= F(
            28, 10000
        )
        assert F(163, 10) ** 2 > 265
        g = integrate_square(l)
        best = F(100)
        for r in range(32):
            mid = F(1, 3) + F(2 * r + 1, 96)
            var = g * (mid**2 + (1 - mid) ** 2 / 2 - F(1, d))
            top = F(1 + isqrt(int(var * 10**36)), 10**18)
            t = F(1 + isqrt(int(d * mid * 10000)), 100)
            for delta, b0 in [(F(x, 10000), D + 1), (F(y, 10000), F(1))]:
                A = []
                B = []
                C = []
                for j in range(5):
                    p = F(1, 3) + F(4 * r + j, 192)
                    u = d * p
                    root = (var + g * (3 * mid - 1) * (p - mid) / 2) / top
                    m = root - u0 * (u - 1)
                    v = (u + t * t) / (2 * t)
                    h = F(51, 50) * u0 + E * v
                    fee = 2 * E * m + u * E**2 + F(51, 50) * u0 * m + e * v * m
                    denom = D + u - m * m + 2 * h * m
                    A.append((1 - delta) * D * m * m - (delta * b0 + fee) * denom)
                    B.append(denom)
                    C.append(m - 2 * h)
                    assert F(51, 50) * m >= root > 0 and v * v >= u
                for row in [A, B, C]:
                    least = min(coefficients(row))
                    assert least > 0, (l, r, float(least))
                    best = min(best, least)
        print("Polynomial rank check", l, float(best), flush=True)


if __name__ == "__main__":
    check()
