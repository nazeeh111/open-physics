"""Exact rational changes of basis and sphere weights for the hemisphere comparison."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise
from math import comb, factorial

ODD = range(1, 12, 2)
LAMBDA = [
    F(x, 10**8) for x in (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
]
LP = {
    l: [
        F(
            (-1) ** j * factorial(2 * l - 2 * j),
            2**l * factorial(j) * factorial(l - j) * factorial(l - 2 * j),
        )
        for j in range(l // 2 + 1)
    ]
    for l in ODD
}
HEM = [sum(v / (l - 2 * j + 1) for j, v in enumerate(LP[l])) for l in ODD]
B0 = sum(t * (2 * l + 1) * h * h for l, t, h in zip(ODD, LAMBDA, HEM))


def check(b, msg="invalid comparison"):
    if not b:
        raise ValueError(msg)


def add(q, r):
    z = [0] * max(len(q), len(r))
    for a in [q, r]:
        for i, v in enumerate(a):
            z[i] += v
    return z


def scale(q, c):
    return [c * v for v in q]


def mul(q, r):
    z = [0] * (len(q) + len(r) - 1)
    for i, v in enumerate(q):
        for j, w in enumerate(r):
            if v and w:
                z[i + j] += v * w
    return z


def power(q, n):
    r = [1]
    for _ in range(n):
        r = mul(r, q)
    return r


def value(q, x):
    v = 0
    for a in reversed(q):
        v = v * x + a
    return v


def bern(q, n):
    check(len(q) <= n + 1)
    return [
        sum(F(comb(i, k), comb(n, k)) * q[k] for k in range(min(i + 1, len(q))))
        for i in range(n + 1)
    ]


def pair_plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def pair_times(a, c):
    return (a[0] * c, a[1] * c)


def weights(lo, hi, n, cc):
    # I_{k,p} is the integral of t^k/(1+t^2)^p. Each result is a+b*(arctan hi - arctan lo).
    @lru_cache(None)
    def integ(k, p):
        if k >= 2:
            return pair_plus(integ(k - 2, p - 1), pair_times(integ(k - 2, p), -1))
        if k == 1:
            check(p > 1)
            return (
                (F(1 + lo * lo) ** (1 - p) - F(1 + hi * hi) ** (1 - p)) / (2 * p - 2),
                0,
            )
        if p == 1:
            return (0, F(1))
        a = (hi / (1 + hi * hi) ** (p - 1) - lo / (1 + lo * lo) ** (p - 1)) / (
            2 * p - 2
        )
        return pair_plus((a, 0), pair_times(integ(0, p - 1), F(2 * p - 3, 2 * p - 2)))

    x = (hi - lo) / (1 + lo * hi)
    check(0 < x < F(2, 3))
    # Alternating arctan series with all operations rounded down in units of 10^-92.
    T = 10**92
    a = sum((T * (-1) ** j * x ** (2 * j + 1)) // (2 * j + 1) for j in range(300))
    check(T * x**601 < 1)
    theta = (F(a, T), F(a + 301, T))
    ww = []
    for j, c in enumerate(cc):
        b = mul(power([-lo, 1], j), power([hi, -1], n - j))
        poly = scale(mul(b, [1, 0, -1]), 2 * c * comb(n, j) / (hi - lo) ** n)
        p = (0, 0)
        for k, v in enumerate(poly):
            p = pair_plus(p, pair_times(integ(k, n // 2 + 2), v))
        ends = [p[0] + p[1] * t for t in theta]
        B = 10**37
        a = (min(ends) * B) // 1
        b = -((-max(ends) * B) // 1)
        check(0 < a <= b <= a + 2, ("weight", j, a, b))
        ww.append((F(a, B), F(b, B)))
    check(
        sum(a for a, b in ww)
        <= 2 * hi / (1 + hi * hi) - 2 * lo / (1 + lo * lo)
        <= sum(b for a, b in ww)
    )
    return ww


class Panel:
    def __init__(self, lo, hi, n):
        self.lo, self.hi, self.n = lo, hi, n
        t = [lo, hi - lo]
        self.a = a = add([1], mul(t, t))
        self.z = scale(t, 2)
        self.r = add([1], scale(mul(t, t), -1))
        self.order = n // 2
        self.cc = bern(power(a, self.order), n)
        check(min(self.cc) > 0)
        self.w = weights(lo, hi, n, self.cc)

    def expand(self, f):
        return [x / y for x, y in zip(bern(f, self.n), self.cc)]

    def associated(self, l, m):
        if m > l:
            return [F(0)] * (self.n + 1)
        # (-1)^m (1-z^2)^(m/2) P_l^(m)(z)
        q = [0]
        for j, coeff in enumerate(LP[l]):
            k = l - 2 * j
            if k >= m:
                v = coeff * F(factorial(k), factorial(k - m))
                q = add(
                    q,
                    scale(mul(power(self.z, k - m), power(self.a, self.order - k)), v),
                )
        return self.expand(mul(q, power(scale(self.r, -1), m)))

    def radial(self, m):
        return self.expand(mul(power(self.r, m), power(self.a, self.order - m)))

    def taper(self, k):
        h = power([1, -1], k)
        r = (k + 1) // 2
        return (
            self.expand(mul(h, power(self.a, self.order - r))),
            self.expand(mul(mul(self.z, h), power(self.a, self.order - 1 - r))),
        )


class Chart:
    def __init__(self, split, n, taper):
        check(split[0] == 0 and split[-1] == 1 and n in (6, 22))
        self.degrees = range(1, n // 2 + 1, 2)
        self.lam = LAMBDA if n == 22 else [F(1), F(-7, 10)]
        pp = [Panel(a, b, n) for a, b in pairwise(split)]
        self.w = [w for p in pp for w in p.w]
        self.n = len(self.w)
        self.q = {
            (l, m): [x for p in pp for x in p.associated(l, m)]
            for l in self.degrees
            for m in range(l + 1)
        }
        self.z = self.q[1, 0]
        self.p, self.zp = pp[0].taper(taper)
        self.p.extend([F(0)] * (self.n - n - 1))
        self.zp.extend([F(0)] * (self.n - n - 1))
        self.rad = {
            m: [x for p in pp for x in p.radial(m)] for m in [3, 5] if m <= n // 2
        }
        self.f = [
            sum(
                a * (2 * l + 1) * h * self.q[l, 0][i]
                for l, a, h in zip(self.degrees, self.lam, HEM)
            )
            for i in range(self.n)
        ]
        check(self.f[0] == self.z[0] == self.zp[0] == 0)
        check(self.p[0] == 1 and min(self.z[1:]) > 0)
        check(all(0 <= x <= 1 for x in self.p))
        for p in pp:
            check(
                sum(p.cc[j] * comb(n, j) for j in range(n + 1))
                == 2**n * (1 + ((p.lo + p.hi) / 2) ** 2) ** (n // 2)
            )
        check(sum(a for a, b in self.w) <= 1 <= sum(b for a, b in self.w))

    def zonal(self, v):
        return [
            sum(c * self.q[l, 0][i] for c, l in zip(v, self.degrees, strict=True))
            for i in range(self.n)
        ]
