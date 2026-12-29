"""Exact checks of the three illustrations. Run with Python 3.12 and -BSO."""

from fractions import Fraction as F
from math import factorial


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def chebyshev(n, x):
    """Return T_n(x) and its derivative."""
    a, b, da, db = 1, x, 0, 1
    for _ in range(n):
        a, b, da, db = b, 2 * x * b - a, db, 2 * (b + x * db) - da
    return a, da


def hexagon():
    # Newton sums for v^6+1/2, in descending coefficient order.
    c = [1, 0, 0, 0, 0, 0, F(1, 2)]
    sums = [0]
    for j in range(1, 7):
        sums.append(-j * c[j] - sum(c[i] * sums[j - i] for i in range(1, j)))
    for k, h, L in ((2, 1, 1), (17, 16, 10**22), (10**40, 1, 10**25)):
        moments = [L * F(p, 2) + F(h, k) for p in sums[1:]]
        require(moments == [F(h, k)] * 5 + [F(h, k) - F(3 * L, 2)], "moments")
        require((k - h) * (3 * L) + h * (3 * L + 1) == 3 * k * L + h, "slot degrees")

    # Seven evaluations determine the polynomial identity of degree at most six.
    for x in range(-3, 4):
        lhs = chebyshev(6, x)[0] - 1
        require(lhs == 2 * (x**2 - 1) * (4 * x**2 - 1) ** 2, "peak factorization")
    xs = (1, F(1, 2), F(-1, 2), -1)
    require([(1 - F(x)) / 2 for x in xs] == [0, F(1, 4), F(3, 4), 1], "marked values")
    print("Regular hexagon, six moments, balanced degrees and four peak values verified")


def phase_jump():
    for L in (2, 3, 10**40):
        a = F(1, 2 * L)
        w = 2 * a**2 + a
        require(a**2 < w < 1, "reflected pair inside the disk")
        require(2 * L**2 * a - L == 0, "second moment")
        require(2 * L**2 * (2 * a**2 - w) + L == 0, "fourth moment")

    # As polynomials in x=cos(theta), these identities have degree at most five.
    for x in range(-2, 4):
        t2, d2 = chebyshev(2, x)
        t4, d4 = chebyshev(4, x)
        t5, d5 = chebyshev(5, x)
        f = 4 * x**2 + 2 * x - 1
        require(t5 - 1 == (x - 1) * f**2, "interior peak")
        require(2 * x * (F(d4, 4) - F(d2, 2)) + 1 == F(d5, 5), "primitive derivative")
        require(2 * t2 + 2 * x + 1 == f, "second Chebyshev value")
        require(t4 - x == (2 * x**2 - x - 1) * f, "fourth Chebyshev value")

    # At the positive zero x of f the gain over the endpoint is
    # 3x/4+1/2+(log x)/2. Bound log x below by -5/4 using exp(5/4)>10/3.
    r = F(3, 10)
    require(4 * r**2 + 2 * r - 1 < 0, "positive zero exceeds 3/10")
    require(sum(F(5, 4) ** j / factorial(j) for j in range(5)) > 1 / r, "exponential")
    require(3 * r / 4 + F(1, 2) - F(5, 8) > 0, "strict interior gain")
    print("Boundary family, primitive derivative and strict interior gain verified")


def difference(a, y, s):
    """Return p and q such that the plotted difference is (p-sqrt(q))/2."""
    d = a * s**2
    c = (y - 2 * a) * s**2
    return 2 + (3 - 2 * d) * c, c**2 + 4 + 4 * c * d


def symmetric():
    positive = F(1, 7), F(1)
    negative = F(2, 3), F(1, 6)
    require(difference(*positive, 1) == (F(193, 49), F(241, 49)), "sample I")
    require(difference(*negative, 1) == (F(1, 18), F(9, 4)), "sample II")
    cases = 0
    for i in range(1, 43):
        for j in range(1, 43):
            a, y = F(i, 42), F(j, 42)
            w = 2 * a**2 + y * a
            if w > 1:
                continue
            weight = 2 * a / y
            require(2 * a - y * weight == 0, "second moment")
            require(2 * (2 * a**2 - w) + y**2 * weight == 0, "fourth moment")
            require(w - 2 * a * y == -a * (y - 2 * a), "coefficient of degree two")
            for h in range(1, 11):
                p, q = difference(a, y, F(h, 10))
                require(q > 0, "positive discriminant")
                sign = -1 if p < 0 else (p**2 > q) - (p**2 < q)
                require(sign == (y > 2 * a) - (y < 2 * a), "denominator ordering")
            cases += 1
    print(f"Samples I and II verified. Checked {cases} symmetric systems at ten scales each.")


if __name__ == "__main__":
    hexagon()
    phase_jump()
    symmetric()
