"""Exact coefficient calculation for two compressed qutrit measurements."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise
from math import comb, lcm, prod


def require(cond, what):
    if not cond:
        raise ArithmeticError(what)


# Exponents occupy individual bytes, starting with w.
STEP = (1, 256, 65536, 16777216)


def degree(index, j):
    return (index // STEP[j]) % 256


class Poly:
    def __init__(self, value):
        if isinstance(value, dict):
            self.c = {i: a for i, a in value.items() if a}
        elif isinstance(value, Poly):
            self.c = value.c
        else:
            self.c = {0: Q(value)} if value else {}

    def __add__(self, b):
        c = defaultdict(int, self.c)
        for i, a in Poly(b).c.items():
            c[i] += a
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly({i: -a for i, a in self.c.items()})

    def __sub__(self, b):
        return self + -Poly(b)

    def __rsub__(self, b):
        return Poly(b) + -self

    def __mul__(self, b):
        b = Poly(b)
        c = defaultdict(int)
        for i, a in self.c.items():
            for j, v in b.c.items():
                require(
                    all(degree(i, m) + degree(j, m) < 256 for m in range(4)),
                    "exponent overflow",
                )
                c[i + j] += a * v
        return Poly(c)

    __rmul__ = __mul__

    def __truediv__(self, b):
        return self * (Q(1) / b)

    def __pow__(self, n):
        p = Poly(1)
        for _ in range(n):
            p *= self
        return p


k = Q(107, 500)
a = Q(41, 50)
lam = Q(4999, 5000)
top = Q(93, 500)
w, e, f, t = (Poly({i: Q(1)}) for i in STEP)
theta = lam * (Q(1, 3) + w**2 / 5 + w**4 / 7)
delta = w * w * theta


def raw(x, y):
    A = 1 - (a + 1 / a) * x
    B = 1 - (a + 1 / a) * y
    m = lam - (x + k * y) / a
    L = m + delta - A
    K = m + delta - k * B
    return (
        m * (L * K - k * t * t * A * B),
        (K * A + k * L * B) / 2,
        k * t * A * B,
        K * A - k * L * B,
    )


def polynomial(zeta, j, endpoint):
    u, v = raw(e, f), raw(f, e)

    def both(i):
        return (1 - zeta) * u[i] * v[3] + (1 + zeta) * v[i] * u[3]

    M = u[3] * v[3]
    C, D, E = map(both, range(3))
    P = D + E - zeta * j * M
    J = D - E - zeta * (2 - j) * M
    N = (
        (1 - 3 * t) * (1 - w * w)
        + 2 * (1 + w) * (e + f) / (1 - top)
        + 2 * w * w * (1 - t)
    )
    if endpoint:
        N = Poly(0)
    return C * (3 - t) - theta * (P * (1 + t) * N + J * (1 - t) * (w * w * (3 - t) - N))


@lru_cache(None)
def transform(n, lo, hi):
    d = lcm(lo.denominator, hi.denominator)
    p, q = int(lo * d), int(hi * d)
    # For each j, coefficients of (p+q z)^j (d+d z)^(n-j).
    return tuple(
        tuple(
            d ** (n - j)
            * sum(
                comb(j, l) * p ** (j - l) * q**l * comb(n - j, i - l)
                for l in range(max(0, i - (n - j)), min(j, i) + 1)
            )
            for i in range(n + 1)
        )
        for j in range(n + 1)
    )


def move(coeff, axis, n, lo, hi):
    H = transform(n, lo, hi)
    step = STEP[axis]
    r = defaultdict(int)
    for ind, a0 in coeff.items():
        j = degree(ind, axis)
        first = ind - j * step
        for i, b in enumerate(H[j]):
            if b:
                r[first + i * step] += a0 * b
    return dict(r)


def scaled(p):
    m = tuple(max(degree(i, j) for i in p.c) for j in range(4))
    D = lcm(*(v.denominator for v in p.c.values()))
    return (m, {i: v.numerator * (D // v.denominator) for i, v in p.c.items()})


def verify_box(p, lo, hi, tl, th):
    m, c = scaled(p)
    require(m == (18, 5, 5, 3), "degree")
    for i, (l, h) in enumerate([(lo, hi), (0, top), (0, top), (tl, th)]):
        c = move(c, i, m[i], Q(l), Q(h))
    size = prod(v + 1 for v in m)
    require(len(c) == size, "missing coefficient")
    require(min(c.values()) > 0, "nonpositive coefficient")
    return size


def constants():
    log10 = sum(2 * Q(9, 11) ** (2 * j + 1) / (2 * j + 1) for j in range(20))
    require(log10 > Q(23, 10), "logarithmic mean")
    trigger = 1 - Q(7, 100000)
    g = Q(7887, 5000)
    require(
        3 * (g - 1) ** 2 > 1 and trigger - k * g > Q(842, 1000) * (1 - k), "single norm"
    )
    require(Q(1001, 1000) - (1 - Q(10, 69)) * top < Q(842, 1000), "minor eigenvalue")
    require(lam + (1 + k) * Q(1, 10000) < trigger, "joint variance")
    require((1 + k) * (Q(10, 69) + Q(1, 400)) < lam * (1 - a), "joint leakage")
    lo = Q(2, 5)
    dmin = lam * (lo**2 / 3 + lo**4 / 5 + lo**6 / 7)
    dmax = lam * (Q(1, 3) + Q(1, 5) + Q(1, 7))
    require(Q(59, 1000) < dmin < dmax < Q(677, 1000), "shift")
    mmin = lam - (1 + k) * top / a
    amin = 1 - (a + 1 / a) * top
    lmax = (lam + dmax) / amin - 1
    jmin = lam + dmin - top / a - k
    require(mmin > Q(724, 1000) and amin > Q(62, 100), "basic bounds")
    require(lam - 1 + dmin - k * top / a > 0 and lmax < Q(171, 100), "first entry")
    require((jmin + k) * (a + 1 / a) > k / a and jmin > Q(615, 1000), "second entry")
    require(jmin > k * lmax and jmin > k * dmax / mmin and 3 * jmin / 8 > k, "divisor")
    p = (1 + k) / 2
    require(p * g < 1 and p - k * g > 0, "trace criterion")
    # Its numerator minus 1.735 times its denominator decreases up to g
    # on [1,g], which contains 1+1/sqrt(3).
    require(1 - k * g * g > Q(1735, 1000) * (p - k * g), "trace threshold")
    z = Q(397, 1000)
    H = sum(z ** (2 * i) / (2 * i + 1) for i in range(7)) + z**14 / (15 * (1 - z * z))
    d = 2 * (1 - z * z) / (3 - 2 * z * z)
    h = 1 / (H * (3 - 2 * z * z))
    require(4 * k * d < 1 + k, "determinant monotonicity")
    require(1 - (1 + k) * (d + h) + 4 * k * d * h < -Q(1, 20000), "limiting example")
    print("Scalar and spectral comparisons passed.", flush=True)


def verify():
    constants()
    entries = 0
    cases = [
        (20, 21, Q(1, 8), 0, False, [0, 20, 25, 30, 40, 80]),
        (20, 21, Q(1, 8), 2, False, [0, 20, 30, 40, 80]),
        (20, 21, Q(1, 8), 2, True, [0, 16]),
        (21, 50, Q(0), 0, False, [0, 20, 30, 40, 80]),
    ]
    for lower, upper, zeta, i, end, cuts in cases:
        p = polynomial(zeta, i, end)
        require(cuts[0] == 0 and cuts[-1] == (16 if end else 80), "endpoints")
        for left, right in pairwise(cuts):
            require(left < right, "ordered cuts")
            entries += verify_box(
                p, Q(lower, 50), Q(upper, 50), Q(left, 80), Q(right, 80)
            )
        print(
            "w in",
            Q(lower, 50),
            Q(upper, 50),
            "i =",
            i,
            "lower" if end else "upper",
            "endpoint,",
            len(cuts) - 1,
            "boxes",
            flush=True,
        )
    require(entries == 38304, "coverage")
    print(entries, "integer coefficients strictly positive")


if __name__ == "__main__":
    verify()
