"""Exact finite certificate for the angular polynomial and exponent.

Python 3.10+ with the standard library. This calculation uses no sampling
of angles and no floating-point evaluations of any elementary function.
It certifies the two one-variable inequalities in the pressure estimate.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt, lcm

C = (17835, 5548, 2068, 1172, 604, 387, 210, 135, 67, 40, 14, 7)
DEG = 50
SECTORS = ((Q(1, 2), Q(2601, 5002)), (Q(85355, 100000), Q(2500, 2501)))


def polynomials():
    # F(arccos u) in ascending powers of s = u^2, times 10^6.
    f = [10**6 - sum(C)] + [0] * 48
    prev, cur = [1], [-1, 2]
    for k in range(1, 49):
        if k % 4 == 0:
            for j, v in enumerate(cur):
                f[j] += C[k // 4 - 1] * v
        nxt = [0] * (len(cur) + 1)
        for j, v in enumerate(cur):
            nxt[j] -= 2 * v
            nxt[j + 1] += 4 * v
        for j, v in enumerate(prev):
            nxt[j] -= v
        prev, cur = cur, nxt
    assert sum(f) == 10**6 and f[0] == 10**6
    p = [Q(v * (2 * j + 1), 10**6) for j, v in enumerate(f)]
    q = p + [Q(0)]
    for j in range(49):
        q[j + 1] -= p[j] + Q(f[j], 10**6)
    r = [Q(1) + Q(43, 10000), Q(-1)] + [Q(0)] * (DEG - 1)
    w = [Q(0)] * (DEG + 1)
    d = [Q(0)] * (DEG + 1)
    for j, v in enumerate(p):
        w[j + 1] -= v
        w[j + 2] += v
        for i in range(j):
            t = v / (2 * i + 1)
            r[j - i] += t
            r[j + 1 - i] -= t
    for j, v in enumerate(q):
        for i in range(j):
            d[j - 1 - i] += v * Q(comb(2 * i, i), 4**i)
    return r, w, d


def bernstein(r, w, d):
    # The same positive denominator is omitted from all controls.
    polys = [tuple(v / comb(DEG, j) for j, v in enumerate(poly))
             for poly in (r, w, d)]
    den = lcm(*(v.denominator for poly in polys for v in poly))
    return tuple(tuple(sum(comb(j, k) * int(poly[k] * den)
                           for k in range(j + 1))
                       for j in range(DEG + 1)) for poly in polys)


def split(controls):
    # de Casteljau at the midpoint, with 2^DEG absorbed in the denominator.
    left, right = [], []
    row = controls
    for shift in range(DEG, -1, -1):
        left.append(row[0] << shift)
        right.append(row[-1] << shift)
        row = tuple(x + y for x, y in zip(row, row[1:]))
    return tuple(left), tuple(reversed(right))


def odd_sum(z):
    return sum(z**k / k for k in range(1, 18, 2))


LOG2_HALF_LOWER = odd_sum(Q(1, 3))


@lru_cache(None)
def lower(s):
    # B(s)=atanh(sqrt(s))/sqrt(s) is increasing. Evaluate at a rational
    # lower bound x using log((1+x)/(1-x)) and two positive series.
    assert 0 <= s < 1
    m = 2**40
    k = isqrt((s.numerator * m**2) // s.denominator)
    if k == 0:
        return Q(1)
    x = Q(k, m)
    assert x**2 <= s
    y = (1 + x) / (1 - x)
    b = 0
    while y >= 2:
        b += 1
        y /= 2
    assert 1 <= y < 2
    z = (y - 1) / (y + 1)
    return (b * LOG2_HALF_LOWER + odd_sum(z)) / x


def certificate(left, right, a, b, poles, depth=0):
    if right < a or left > b:
        return (0, 0)
    r, w, d = poles
    if max(d) < 0 and max(w) <= 0:
        v = lower(left)
        if all(x * v.denominator + y * v.numerator < 0
               for x, y in zip(r, w)):
            return (1, depth)
    assert depth < 17, (left, right, max(w) > 0, max(d) >= 0)
    subleft, subright = zip(*(split(c) for c in poles))
    mid = (left + right) / 2
    nl, dl = certificate(left, mid, a, b, subleft, depth + 1)
    nr, dr = certificate(mid, right, a, b, subright, depth + 1)
    return nl + nr, max(dl, dr)


def check():
    assert __debug__, "rerun without -O"
    assert sum(C) == 28087 and min(C) > 0
    assert (4 * SECTORS[1][0] - 2) ** 2 < 2
    assert SECTORS[0][1] == Q(51**2, 2 * (50**2 + 1))
    assert SECTORS[1][1] == Q(50**2, 50**2 + 1)
    assert 301**2500 > 4096 * 300**2500
    j = -Q(43, 10000)
    j0 = j + Q(1, 2500) * (1 - j)
    assert j0 < 0
    assert (1 - Q(3, 8192)) * (j0 - 1) + Q(301, 300) < 0
    poles = bernstein(*polynomials())
    for a, b in SECTORS:
        n, d = certificate(Q(0), Q(1), a, b, poles)
        assert n > 0
        print(f"[{a}, {b}] passed with {n} intervals, depth {d}")
    print("Both angular sectors, normal derivative and exponent passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
