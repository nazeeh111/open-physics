"""Enclose the stationary branch with dyadic roots and a binomial series."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

S = 1 << 96


def up(a, b):
    return -((-a) // b)


def lo(x):
    return x.numerator * S // x.denominator


def hi(x):
    return up(x.numerator * S, x.denominator)


@lru_cache(None)
def nodes(n):
    """Full periodic trapezoid on |cos|, folded to a quadrant."""
    if n == 4:
        return ((S, S), (0, 0))
    half = nodes(n // 2)
    inner = half + tuple((-h, -l) for l, h in reversed(half[:-1]))
    out = [(isqrt((S + l) * S // 2), isqrt((S + h) * S // 2) + 1) for l, h in inner]
    out[0], out[-1] = (S, S), (0, 0)
    if len(out) != n // 4 + 1:
        raise ArithmeticError("invalid node count")
    return tuple(out)


def solve(w, v, c):
    # (2-3v)x + (2+2v)x^3 = 2wc. For x in [0,1/2]
    # the left side increases in x and decreases in v.
    left = 0
    right = S // 2
    a = (2 * S - 3 * v) * S * S
    b = 2 * (S + v)
    d = 2 * w * c * S * S
    if d < 0 or (a + b * right**2) * right <= d:
        raise ArithmeticError("unbracketed cubic root")
    while right - left > 1:
        m = (right + left) // 2
        if (a + b * m * m) * m <= d:
            left = m
        else:
            right = m
    return left


def j_bounds(l, r):
    # G(h)/h = int_0^1 (1-X s^2)^(3/2) ds, X=h^2.
    # All terms starting at X^2 are positive with coefficient below 1.
    if l < 0 or r > S // 8:
        raise ArithmeticError("binomial range")
    a = S - up(r, 2)
    b = S - l // 2
    left = 3 * l * l // (8 * S)
    right = up(3 * r * r, 8 * S)
    for k in range(2, 25):
        a += left // (2 * k + 1)
        b += up(right, 2 * k + 1)
        left = left * l * (2 * k - 3) // ((2 * k + 2) * S)
        right = up(right * r * (2 * k - 3), (2 * k + 2) * S)
    return a, b + up(S, 7 * 8**24)


def enclose(w0, w1, v0, v1, n):
    if not 0 < w0 <= w1 <= F(11, 50) or not F(23, 100) <= v0 <= v1 <= F(51, 200):
        raise ValueError("parameter box")
    wl, wh, vl, vh = lo(w0), hi(w1), lo(v0), hi(v1)
    s = [0] * 6
    for i, (c, d) in enumerate(nodes(n)):
        x = solve(wl, vl, c)
        y = solve(wh, vh, d) + 1
        l = x * x * S // (S * S + x * x)
        r = up(y * y * S, S * S + y * y)
        a, b = j_bounds(l, r)
        h = isqrt(l * S)
        k = isqrt(r * S) + 1
        vals = (
            l,
            r,
            l * l // S,
            up(r * r, S),
            c * h * a // (S * wh),
            up(d * k * b, S * wl),
        )
        mult = 2 if i in (0, n // 4) else 4
        for j, z in enumerate(vals):
            s[j] += mult * z
    # Uniform strip bound for the three full periodic functions.
    error = 32 / (F(8, 3) ** (n // 5) - 1)
    m, M, b, B, k, K = [
        F(z, n * S) + (error if i % 2 else -error) for i, z in enumerate(s)
    ]
    return (
        (3 * (1 - M) / 2, 3 * (1 - m) / 2),
        (7 * (1 - 6 * M + 5 * b) / 8, 7 * (1 - 6 * m + 5 * B) / 8),
        (k, K),
    )


def point(w, v):
    if not w:
        k = 1 / (2 - 3 * v)
        return (F(3, 2),) * 2, (F(7, 8),) * 2, (k, k)
    return enclose(w, w, v, v, 128)


def branch():
    # Lower endpoint of v: v K < 8 Q / 35. Upper: opposite.
    for j, v in enumerate((F(23, 100), F(51, 200))):
        prev = point(F(0), v)
        for i in range(1, 12):
            nxt = point(F(i, 50), v)
            if j == 0:
                ok = v * prev[2][1] < 8 * nxt[1][0] / 35 - F(1, 1000)
            else:
                ok = v * nxt[2][0] > 8 * prev[1][1] / 35 + F(1, 1000)
            if not ok:
                raise ArithmeticError(("branch sign", i, v))
            prev = nxt
    v = F(237, 1000)
    (p, _), (_, q), (k, K) = point(F(11, 50), v)
    if not v * k > 8 * q / 35 + F(1, 1000) or not 8 * p > 35 * K * F(507, 1000):
        raise ArithmeticError("terminal slope")


def root(a, b):
    s = isqrt(8 * S * S // 5)

    def v(w, upper):
        return w * F(s + int(upper), S)

    for w in (a, b):
        vl, vh = v(w, False), v(w, True)
        _, (q, Q), (k, K) = enclose(w, w, vl, vh, 512)
        if not (vh * K < 8 * q / 35 if w == a else vl * k > 8 * Q / 35):
            raise ArithmeticError(("root sign", w))
    (p, P), _, (k, K) = enclose(a, b, v(a, False), v(b, True), 512)
    return (8 * p / (35 * K), 8 * P / (35 * k)), (p * p / 3, P * P / 3)
