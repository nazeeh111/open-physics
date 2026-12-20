"""Interval geometry for the spherical cells."""

from fractions import Fraction as F
from math import isqrt

from legendre import need

Q = 1 << 270
ONE = (Q, Q)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def times(x, y):
    z = [a * b for a in x for b in y]
    return min(z) // Q, -(-max(z) // Q)


def scale(x, a, b=1):
    need(b > 0)
    p, q = sorted((a * x[0], a * x[1]))
    return p // b, -(-q // b)


def exact(x):
    return scale(ONE, x.numerator, x.denominator)


def sqrt(v):
    need(v[0] >= 0)
    return isqrt(v[0] * Q), isqrt(v[1] * Q) + 1


def atan(n):
    x = sum((-1) ** k * (Q // ((2 * k + 1) * n ** (2 * k + 1))) for k in range(100))
    need(n**201 > Q)
    return x - 101, x + 101


PI = add(scale(atan(5), 16), scale(atan(239), -4))


def direction(j, n):
    # Taylor series of sin and cos at an angle in [-pi,pi].
    x = scale(PI, j if j <= n else j - 2 * n, n)
    a = neg(times(x, x))

    def series(shift):
        term = ONE
        for k in range(75, 0, -1):
            r = 2 * k + shift
            term = add(ONE, scale(times(a, term), 1, r * (r - 1)))
        return times(x, term) if shift else term

    from math import factorial

    need(factorial(151) > 4**151 * Q)
    return add(series(0), (-1, 1)), add(series(1), (-1, 1))


def axis_moment(b):
    # ||t B||^2 / ||B||^2 for the polynomial giving the axis density.
    den = sum((4 * j + 1) * v * v for j, v in enumerate(b))
    top = sum(
        F(((2 * j + 1) * v + (2 * j + 2) * w) ** 2, 4 * j + 3)
        for j, (v, w) in enumerate(zip(b, b[1:] + [0]))
    )
    return top / den
