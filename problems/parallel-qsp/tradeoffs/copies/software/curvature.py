"""Exact checks for the shrinking correction at degree 132.

All polynomial enclosures, normal quantile comparisons and final ranges are
rational. The copy predictions are evaluations of an asymptotic formula.
"""

from fractions import Fraction as Q
from math import comb, factorial, isqrt

from row_mass import C, require


def polys():
    """Return P, Q and the binary target divided by c in ascending order."""
    t = [0] * 133
    for j in range(5):
        n = 124 + 2 * j
        w = (-1) ** j * comb(4, j)
        t[n] += w
        for i in range(n + 1):
            t[i] += (-1) ** i * w * comb(n, i)
    p = derivative(t)
    q = [0] * 133
    for i, term in enumerate(p):
        q[i] += (2 * i + 1) * term
        q[i + 1] -= 2 * (i + 1) * term
    return p, q, t


def derivative(p):
    return [i * p[i] for i in range(1, len(p))]


def enclose(coeff, x, y):
    """Termwise enclosures on [x,y], with 0 <= x <= y."""
    require(0 <= x <= y, "polynomial argument")
    lo = hi = Q(0)
    for i, c in enumerate(coeff):
        lo += c * (x if c >= 0 else y) ** i
        hi += c * (y if c >= 0 else x) ** i
    return lo, hi


def sign(p, n, d):
    v = 0
    scale = 1
    for a in p[::-1]:
        v = v * n + a * scale
        scale *= d
    return (v > 0) - (v < 0)


def variance():
    p, q, t = polys()
    m = len(q) - 1
    row = [
        sum(q[i] * 31**i * 1000 ** (m - i) * comb(m - i, j - i) for i in range(j + 1))
        for j in range(m + 1)
    ]
    require(row[:3] == [0] * 3 and min(row[3:74]) > 0 and max(row[74:]) < 0, "sign pattern")
    a, b, d = 17, 18, 1000
    require(969**2 * 33 < 31 * d * d and 982**2 * 33 > 31 * d * d, "domain")
    require(sign(q, a, d) > 0 and sign(q, b, d) < 0, "bracket")
    for _ in range(88):
        mid = a + b
        a, b, d = 2 * a, 2 * b, 2 * d
        if sign(q, mid, d) >= 0:
            a = mid
        else:
            b = mid
    x, y = Q(a, d), Q(b, d)
    tl, tu = enclose(t, x, y)
    pl, pu = enclose(p, x, y)
    ql, qu = enclose(derivative(q), x, y)
    require(pl > 0 and qu < 0, "simple stationary point")
    vl = C * C * x * (1 - x) * pl**2
    vu = C * C * y * (1 - y) * pu**2
    kl = -qu / (2 * vu * pu)
    ku = -ql / (2 * vl * pl)
    return ((x, y), (C * tl, C * tu), (vl, vu), (kl, ku))


def atan(b):
    def series(n):
        return sum(Q((-1) ** i, (2 * i + 1) * b ** (2 * i + 1)) for i in range(n))

    return series(22), series(23)


def quantile():
    """Test both sides of the 0.975 normal quantile."""
    a, b = atan(5)
    c, d = atan(239)
    lower, upper = 16 * a - 4 * d, 16 * b - 4 * c

    def integral(t, n):
        return sum(
            (-1) ** i * t ** (2 * i + 1) / ((2 * i + 1) * factorial(i) * 2**i) for i in range(n)
        )

    l = Q(19599639845400, 10**13)
    r = Q(19599639845401, 10**13)
    require(integral(l, 33) ** 2 < 2 * lower * Q(19, 40) ** 2, "quantile low")
    require(integral(r, 32) ** 2 > 2 * upper * Q(19, 40) ** 2, "quantile high")
    return l, r


def root(x):
    a = 10**22
    b = isqrt(x.numerator * a * a // x.denominator)
    return Q(b, a), Q(b + 1, a)


def display(key, pair, places=12):
    lo, hi = pair
    d = 10**places
    print(key, "times", d, "between", lo * d // 1, "and", -((-hi * d) // 1))


def main():
    y, t, v, k = variance()
    for key, pair in zip(
        ("tail", "target", "variance", "curvature"), (y, t, v, k), strict=True
    ):
        display(key, pair)
    a, b = quantile()
    p, q = root(k[0])[0], root(k[1])[1]
    values = (a * a * v[0] * 10000, b * b * v[1] * 10000)
    correction = (200 * v[0] * a * p, 200 * v[1] * b * q)
    prediction = (values[0] - correction[1], values[1] - correction[0])
    for key, pair in zip(
        ("first", "subtraction", "two terms"), (values, correction, prediction), strict=True
    ):
        display(key, pair, 4)
    require(1737736 < values[0] <= values[1] < 1737737, "leading")
    require(1692470 < prediction[0] <= prediction[1] < 1692471, "two terms")


if __name__ == "__main__":
    main()
