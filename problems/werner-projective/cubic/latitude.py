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
    if z * z * 8 > S * S:
        raise ArithmeticError("arcsine range")
    # arcsin z = sum binom(2j,j) z^(2j+1) / 4^j/(2j+1).
    # Bound powers of z by fixed point recursion.
    power = z
    total = 0

    def divide(x, y):
        return -((-x) // y) if upper else x // y

    for j in range(23):
        total += divide(comb(2 * j, j) * power, 4**j * (2 * j + 1))
        power = divide(power * z * z, S * S)
    if upper:
        total += 2 * power
    cosine = isqrt(S * S - z * z) + int(upper)
    return divide(3 * total * S**3 + z * (5 * S * S - 2 * z * z) * cosine, 8 * S**3)


def rectangle(w, W, v, V, m):
    if not 0 < w <= W <= F(22, 100) or not F(230, 1000) <= v <= V <= F(255, 1000):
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
    if 4 * m % 5:
        raise ValueError("quadrature order")
    # P=3/2 times the first average, Q=7/8 times the second.
    # Their bounds below include the corresponding analytic-strip costs.
    err = F(40, 2 ** (4 * m // 5) - 1)
    return (
        F(3 * xs, 2 * m * S * S) - err,
        F(3 * ys, 2 * m * S * S) + err,
        F(7 * qs, 8 * m * S**4) - err,
        F(7 * rs, 8 * m * S**4) + err,
        F(us, m * S * S) / W - err,
        F(vs, m * S * S) / w + err,
    )


def branch():
    def test(w, v):
        if w == 0:
            return F(3, 2), F(3, 2), F(7, 8), F(7, 8), 1 / (2 - 3 * v), 1 / (2 - 3 * v)
        return rectangle(w, w, v, v, 40)

    for v in (F(23, 100), F(51, 200)):
        prev = test(0, v)
        for j in range(1, 23):
            now = test(F(j, 100), v)
            lo = 35 * v * now[4] - 8 * prev[3]
            hi = 35 * v * prev[5] - 8 * now[2]
            if (v < F(1, 4) and hi >= -F(35, 1000)) or (
                v > F(1, 4) and lo <= F(35, 1000)
            ):
                raise ArithmeticError(("side", j, v))
            prev = now
    v = F(237, 1000)
    p, _, _, q, k, K = test(F(11, 50), v)
    if 35 * v * k <= 8 * q + F(35, 1000) or 8000 * p <= 35 * 507 * K:
        raise ArithmeticError("right edge")


def root(a, b):
    def box(x, y):
        def v(w):
            q = F(8, 5) * w * w * S * S
            return isqrt(floor(q))

        low = F(v(x), S)
        high = F(v(y) + 1, S)
        p, P, q, Q, k, K = rectangle(x, y, low, high, 105)
        return 35 * low * k - 8 * Q, 35 * high * K - 8 * q, p, P, q, Q, low, high

    if box(a, a)[1] >= 0 or box(b, b)[0] <= 0:
        raise ArithmeticError("balancing root")
    _, _, p, P, q, Q, l, h = box(a, b)
    return (p * l / Q, P * h / q), (p * p / 3, P * P / 3)
