"""Exact bounds for slot norms in the four-site coalescence example.

Coordinates are t in [0,8/3]. A row (d,h,a,b) denotes the modulus of
(1-t/2)^d (t-Z)^h t^a (t-u)^b with d>0, Re Z<0, Im Z nonzero, 0<u<2.
Dropping constant factors common to the product is harmless for the ratio.
"""

from fractions import Fraction as Q
from math import comb, factorial, lcm


def need(ok, *why):
    if not ok:
        raise ArithmeticError(*why)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def derivative(u, center, height2, row):
    """Integer numerator after clearing the active factors in the log slope."""
    m0, mw, ma, mb = row
    den, num = [1], [0]
    for mass, p, q in [
        (m0, [1], [-2, 1]),
        (mw, [-center, 1], [center * center + height2, -2 * center, 1]),
        (ma, [1], [0, 1]),
        (mb, [1], [-u, 1]),
    ]:
        if not mass:
            continue
        lhs, rhs = mul(num, q), mul(den, p)
        # The extra leading zero of num propagates through the products.
        for i, a in enumerate(rhs):
            lhs[i] += mass * a
        den, num = mul(den, q), lhs
    need(num[-1] == 0 and num[-2] > 0)
    scale = lcm(*(x.denominator for x in num))
    return tuple(int(x * scale) for x in num[:-1])


def split(control):
    """Two child Bernstein lists at the midpoint, scaled by 2**degree."""
    a, b = [], []
    while control:
        shift = len(control) - 1
        a.append(control[0] << shift)
        b.append(control[-1] << shift)
        control = [p + q for p, q in zip(control, control[1:])]
    return a, b[::-1]


def stationary(p, depth):
    """Cover all interior stationary points of the active product on [0,2]."""
    degree = len(p) - 1
    controls = [
        sum(
            comb(i, j) * (factorial(degree) // comb(degree, j)) * (p[j] << j)
            for j in range(i + 1)
        )
        for i in range(degree + 1)
    ]
    stack = [(0, 0, controls)]
    while stack:
        i, d, c = stack.pop()
        if min(c) >= 0 or max(c) <= 0:
            continue
        if d >= depth:
            yield Q(2 * i, 1 << d), Q(2 * i + 2, 1 << d)
            continue
        left, right = split(c)
        if not left[-1]:
            t = Q(2 * i + 1, 1 << d)
            yield t, t
        stack.append((2 * i, d + 1, left))
        stack.append((2 * i + 1, d + 1, right))


def series(w, bits):
    """Bounds on 2**bits * ln(w) by integer interval arithmetic."""
    need(1 <= w <= 2)
    s = 1 << bits
    z = s * (w - 1) / (w + 1)
    a, b = z.numerator // z.denominator, -(-z.numerator // z.denominator)
    c, d = (a * a) >> bits, -((-b * b) >> bits)
    lo = hi = 0
    n = (bits + 2) // 3
    # ln(w) = 2 atanh((w-1)/(w+1)).
    # The tail after n terms is at most 1/((2n+1)*3**(2*n)) < 1/s.
    for j in range(1, 2 * n, 2):
        lo += 2 * a // j
        hi += -(-2 * b // j)
        a, b = (a * c) >> bits, -((-b * d) >> bits)
    return lo, hi + 1


def remove_root(p, t):
    """Divide a polynomial exactly by t-variable minus the given rational root."""
    q = [Q(0)] * (len(p) - 1)
    q[-1] = p[-1]
    for j in range(len(q) - 1, 0, -1):
        q[j - 1] = p[j] + t * q[j]
    need(p[0] + t * q[0] == 0, "stationarity equation")
    scale = lcm(*(v.denominator for v in q))
    return tuple(int(v * scale) for v in q)


class Shape:
    def __init__(self, center, height2, u, bits):
        self.center, self.height2, self.u = map(Q, (center, height2, u))
        need(center < 0 and height2 > 0 and 0 < u < 2)
        self.bits = bits
        self.scale = 1 << (bits + 1)
        self.twos = series(Q(2), bits)

    def log(self, x):
        x = Q(x)
        need(x > 0)
        shift = x.numerator.bit_length() - x.denominator.bit_length()
        y = x / Q(2) ** shift
        if y < 1:
            y *= 2
            shift -= 1
        lo, hi = series(y, self.bits)
        return lo + min(shift * r for r in self.twos), hi + max(shift * r for r in self.twos)

    def bracket(self, row, l, r):
        d, h, a, b = row
        z = self.center
        v = self.height2
        u = self.u
        need(l <= r)
        lo = hi = 0
        for weight, f, g in [
            (2 * d, 1 - l / 2, 1 - r / 2),
            (h, (l - z) ** 2 + v, (r - z) ** 2 + v),
            (2 * a, l, r),
            (2 * b, l - u, r - u),
        ]:
            if not weight:
                continue
            need(f * g > 0, "bracket touches active site")
            low, high = sorted((abs(f), abs(g)))
            lo += weight * self.log(low)[0]
            hi += weight * self.log(high)[1]
        return lo, hi

    def candidates(self, row, fixed=None):
        need(row[0] > 0 and min(row) >= 0 and all(type(x) is int for x in row))
        # All active factors increase for t>2. At 2 the product vanishes.
        points = [(Q(8, 3), Q(8, 3))]
        if not row[2]:
            points.append((Q(0), Q(0)))
        p = derivative(self.u, self.center, self.height2, row)
        if fixed is not None:
            need(0 < fixed < 2 and fixed != self.u)
            p = remove_root(p, fixed)
        points.extend(stationary(p, self.bits))
        return [(self.bracket(row, l, r), l, r) for l, r in points]

    def norm(self, row):
        vals = self.candidates(row)
        lo, hi = map(max, zip(*(v for v, _, _ in vals)))
        need(0 <= hi - lo <= self.scale >> 64, "wide norm interval")
        return lo, hi

    def display(self, x, digits=12):
        lo, hi = x
        need(lo <= hi)
        v = 10**digits
        return lo * v // self.scale, -(-hi * v // self.scale)
