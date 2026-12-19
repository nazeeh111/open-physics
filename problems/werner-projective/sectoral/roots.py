"""A second integration. Shifted angles and direct bisection in the height."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

S = 10**27


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def angle():
    def atan(b):
        total = sum(
            (F((-1) ** j, (2 * j + 1) * b ** (2 * j + 1)) for j in range(24)), F(0)
        )
        return total, total + F(1, 49 * b**49)

    a, A = atan(5)
    b, B = atan(239)
    return 16 * a - 4 * B, 16 * A - 4 * b


@lru_cache(None)
def angles(m):
    # m quadrature nodes in a quadrant. Evaluate cos(pi*r) from
    # either side with alternating partial sums of degrees 38 and 40.
    p, P = angle()
    result = []
    for i in range(m):
        r = F(2 * i + 1, 4 * m)
        l = floor(p * r * S)
        h = ceil(P * r * S)
        if l < 0 or 2 * h >= floor(p * S):
            raise ArithmeticError("trigonometric range")
        low = high = S
        for k in range(2, 41, 2):
            denom = factorial(k) * S ** (k - 1)
            f = l**k // denom
            g = -((-(h**k)) // denom)
            if k % 4 == 2:
                low -= g
                high -= f
            else:
                high += g
                if k < 40:
                    low += f
        if not 0 < low <= high <= S:
            raise ArithmeticError("cosine bounds")
        result.append((low, high))
    return result


def height(w, v, c):
    # Compare z(2-3v+5vz²) with 2wc(1-z²)^(3/2).
    # All quantities are nonnegative and v acts monotonically here.
    a, b = 0, S // 2
    A = (2 * S - 3 * v) * S * S
    B = 5 * v
    rhs = (2 * w * c) ** 2

    def positive(z):
        return (z * (A + B * z**2) * S) ** 2 > rhs * (S**2 - z * z) ** 3

    if not positive(b):
        raise ArithmeticError("height bracket")
    while b - a > 1:
        mid = (a + b) // 2
        if positive(mid):
            b = mid
        else:
            a = mid
    return a


def primitive(z, upper):
    if z * z * 4 > S * S:
        raise ArithmeticError("arcsine range")
    # arcsin z = sum binom(2j,j) z^(2j+1) / 4^j/(2j+1).
    # Bound powers of z by fixed point recursion.
    power = z
    total = 0

    def divide(x, y):
        return -((-x) // y) if upper else x // y

    for j in range(40):
        total += divide(comb(2 * j, j) * power, 4**j * (2 * j + 1))
        power = divide(power * z * z, S * S)
    if upper:
        total += 2 * power
    cosine = isqrt(S * S - z * z) + int(upper)
    return divide(3 * total * S**3 + z * (5 * S * S - 2 * z * z) * cosine, 8 * S**3)


def rectangle(w, W, v, V, m):
    if not 0 < w <= W <= F(522, 1000) or not F(16, 100) <= v <= V <= F(26, 100):
        raise ArithmeticError("parameter ranges")
    a, b = floor(S * w), ceil(S * W)
    d, e = floor(S * v), ceil(S * V)
    xs = ys = qs = rs = us = vs = 0
    for c, C in angles(m):
        z = height(a, d, c)
        t = height(b, e, C) + 1
        xs += S * S - t * t
        ys += S * S - z * z
        qs += (S * S - t * t) * (S * S - 5 * t * t)
        rs += (S * S - z * z) * (S * S - 5 * z * z)
        us += c * primitive(z, False)
        vs += C * primitive(t, True)
    if 4 * m % 10:
        raise ValueError("quadrature order")
    # P=3/2 times the first average, Q=7/8 times the second.
    # Their bounds below include the corresponding analytic-strip costs.
    err = F(100, 2 ** (4 * m // 10) - 1)
    return (
        F(3 * xs, 2 * m * S * S) - err,
        F(3 * ys, 2 * m * S * S) + err,
        F(7 * qs, 8 * m * S**4) - err,
        F(7 * rs, 8 * m * S**4) + err,
        F(us, m * S * S) / W - err,
        F(vs, m * S * S) / w + err,
    )


def point(w, v, n):
    return (
        rectangle(w, w, v, v, n)
        if w
        else (
            F("1.5"),
            F("1.5"),
            F(".875"),
            F(".875"),
            1 / (2 - 3 * v),
            1 / (2 - 3 * v),
        )
    )


def audit(rows):
    def need(ok):
        if not ok:
            raise ArithmeticError("height verification failed")

    def sides(a, b, c, d, n):
        t = point(a, c, n)
        u = point(a, d, n)
        v = point(b, c, n)
        w = point(b, d, n)
        need(35 * c * t[5] < 8 * v[2] and 35 * d * w[4] > 8 * u[3])
        return t[1], w[0], v[4]

    x = F(0)
    for A, B, C, D in rows:
        a, b, c, d = F(A, 10**6), F(B, 10**6), F(C, 10**7), F(D, 10**7)
        need(a == x and a < b and F("0.16") < c < d < F("0.26"))
        h, l, J = sides(a, b, c, d, 65)
        need(250 * l * c >= 57 and (2 - 3 * d) * l >= F("1.8"))
        r = min(F(1), 16 * h / (49 * J))
        upper = F(3, 2) * h * d + F(4, 5) * r
        need(
            (1 - F(3219, 5000) * r) * upper**2 + 3 * r * F(2828, 5000)
            < 3 * ((1 - r) * F(29, 50) + F(7241, 10000) * r)
        )
        x = b
    need(x == F(261, 500))
    a, b = F("0.5210227928850186"), F("0.5210227928850386")
    c, d = F("0.1739499643838097"), F("0.1739499643838497")
    n = 175
    sides(a, b, c, d, n)
    v = (c + d) / 2
    left = point(a, v, n)
    right = point(b, v, n)
    need(35 * v * left[5] < 8 * left[2] and 35 * v * right[4] > 8 * right[3])
    need(16 * left[1] < 49 * left[4] and 16 * right[0] > 49 * right[5])
    pl, pu, ql, qu, jl, ju = rectangle(a, b, c, d, n)
    need(pl * pl > F("1.74"))
    low = pl * pl / 3 - qu * qu / 10 + F(49, 16) * (a * jl) ** 2
    high = pu * pu / 3 - ql * ql / 10 + F(49, 16) * (b * ju) ** 2
    need(F("0.72411632061836") < low <= high < F("0.72411632061845"))
    print(
        "Second branch comparison",
        len(rows),
        "strips. Enclosure scaled by 10^15",
        floor(low * 10**15),
        ceil(high * 10**15),
        flush=True,
    )
