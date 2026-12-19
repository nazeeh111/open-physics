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
    # (2-3v)x + (2+2v)x^3 = 2wc. For x in [0,11/20]
    # the left side increases in x and decreases in v.
    left = 0
    right = 11 * S // 20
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
    if l < 0 or r > S // 4:
        raise ArithmeticError("binomial range")
    a = S - up(r, 2)
    b = S - l // 2
    left = 3 * l * l // (8 * S)
    right = up(3 * r * r, 8 * S)
    for k in range(2, 42):
        a += left // (2 * k + 1)
        b += up(right, 2 * k + 1)
        left = left * l * (2 * k - 3) // ((2 * k + 2) * S)
        right = up(right * r * (2 * k - 3), (2 * k + 2) * S)
    return a, b + up(S, 3 * 4**41)


def enclose(w0, w1, v0, v1, n):
    if not 0 < w0 <= w1 <= F(522, 1000) or not F(4, 25) <= v0 <= v1 <= F(13, 50):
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
    error = 96 / (F(8, 3) ** (n // 10) - 1)
    m, M, b, B, k, K = [
        F(z, n * S) + (error if i % 2 else -error) for i, z in enumerate(s)
    ]
    return (
        (3 * (1 - M) / 2, 3 * (1 - m) / 2),
        (7 * (1 - 6 * M + 5 * b) / 8, 7 * (1 - 6 * m + 5 * B) / 8),
        (k, K),
    )


def sample(w, v, n=256):
    if w:
        return enclose(w, w, v, v, n)
    return (F(3, 2),) * 2, (F(7, 8),) * 2, (1 / (2 - 3 * v),) * 2


def compare(rows):
    # Denominators are 10^6 horizontally and 10^7 vertically.
    edge = 0
    for i, (l, r, u, v) in enumerate(rows):
        if not (l == edge and l < r and 1600000 <= u < v <= 2600000):
            raise ValueError("parameter covering")
        edge = r
        a, b, c, d = F(l, 10**6), F(r, 10**6), F(u, 10**7), F(v, 10**7)
        pa, _, ja = sample(a, c)
        _, qb, jb = sample(b, c)
        _, qc, _ = sample(a, d)
        pd, _, jd = sample(b, d)
        if c * ja[1] >= 8 * qb[0] / 35 or d * jd[0] <= 8 * qc[1] / 35:
            raise ArithmeticError(("bracket", i))
        if pd[0] * c < F("0.228") or pd[0] * (1 - F(3, 2) * d) < F("0.90"):
            raise ArithmeticError(("coefficients", i))
        k = min(F(1), 16 * pa[1] / (49 * jb[0]))
        m2 = 3 * ((1 - k) * F(".58") + k * F(".1585")) / (1 - F(".6438") * k)
        if m2 <= (F(3, 2) * pa[1] * d + F(".8") * k) ** 2:
            raise ArithmeticError(("slope", i))
    if edge != 522000:
        raise ValueError("incomplete width")
    # Isolate one point on the t=7/10 level.
    w = F("0.5210227928850286")
    v = F("0.1739499643838297")
    u = F(1, 10**14)
    a, b, c, d = w - u, w + u, v - 2 * u, v + 2 * u
    _, _, ll = sample(a, c, 512)
    _, qr, _ = sample(b, c, 512)
    _, ql, _ = sample(a, d, 512)
    _, _, rr = sample(b, d, 512)
    if c * ll[1] >= 8 * qr[0] / 35 or d * rr[0] <= 8 * ql[1] / 35:
        raise ArithmeticError("small rectangle")
    p, q, j = sample(a, v, 512)
    if v * j[1] >= 8 * q[0] / 35 or 16 * p[1] >= 49 * j[0]:
        raise ArithmeticError("left endpoint")
    p, q, j = sample(b, v, 512)
    if v * j[0] <= 8 * q[1] / 35 or 16 * p[0] <= 49 * j[1]:
        raise ArithmeticError("right endpoint")
    p, q, j = enclose(a, b, c, d, 512)
    lo = p[0] ** 2 / 3 - q[1] ** 2 / 10 + F(49, 16) * (a * j[0]) ** 2
    hi = p[1] ** 2 / 3 - q[0] ** 2 / 10 + F(49, 16) * (b * j[1]) ** 2
    if not (
        p[0] ** 2 / 3 > F(".58")
        and F(".72411632061836") < lo <= hi < F(".72411632061845")
    ):
        raise ArithmeticError("cubic sign value")
    print(
        "First branch comparison",
        len(rows),
        "strips. Enclosure scaled by 10^15",
        int(lo * 10**15),
        int(hi * 10**15) + 1,
        flush=True,
    )
