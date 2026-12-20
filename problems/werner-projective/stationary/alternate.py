"""Independent projection in powers of z, using positive upper weights on each span."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise
from math import comb, gcd, lcm

DEC = 10**18
UNIT = 1 << 288
SCALE = 10**34
SIG = [
    Q(x, 100000000)
    for x in [100000000, -67987023, 49052272, -25632610, 9223060, -1777802]
]


def ensure(cond, detail):
    if not cond:
        raise ArithmeticError(detail)


def updiv(n, d):
    return -(-n // d)


def upper(q):
    return updiv(q.numerator, q.denominator)


class Poly:
    def __init__(self, values, d=1):
        a = list(values)
        while len(a) > 1 and not a[-1]:
            a.pop()
        if not a:
            a = [0]
        g = gcd(d, *a) * (1 if d > 0 else -1)
        if g != 1:
            a = [x // g for x in a]
            d //= g
        self.a = a
        self.d = d

    def __add__(self, b):
        if not isinstance(b, Poly):
            b = Poly([b.numerator], b.denominator)
        a = self.a + [0] * max(0, len(b.a) - len(self.a))
        c = b.a + [0] * (len(a) - len(b.a))
        d = lcm(self.d, b.d)
        x, y = d // self.d, d // b.d
        return Poly([u * x + v * y for u, v in zip(a, c, strict=True)], d)

    __radd__ = __add__

    def __neg__(self):
        return Poly([-v for v in self.a], self.d)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        if not isinstance(b, Poly):
            return Poly([v * b.numerator for v in self.a], self.d * b.denominator)
        a = [0] * (len(self.a) + len(b.a) - 1)
        for k, x in enumerate(self.a):
            if x:
                for j, y in enumerate(b.a):
                    a[k + j] += x * y
        return Poly(a, self.d * b.d)

    __rmul__ = __mul__

    def __pow__(self, k):
        ensure(k >= 0, "power")
        if k == 0:
            return Poly([1])
        v = self ** (k // 2)
        u = v * v
        return u if k % 2 == 0 else u * self

    def zero(self):
        return not any(self.a)

    def derivative(self):
        return Poly([i * t for i, t in enumerate(self.a) if i], self.d)

    def upper_integral(self):
        # Integral from the variable argument to 1
        l = lcm(*range(1, len(self.a) + 1))
        a = [-v * (l // j) for j, v in enumerate(self.a, 1)]
        return Poly([-sum(a), *a], l * self.d)

    def deflate(self):
        # divide by 1-u
        t = []
        s = 0
        for x in self.a:
            s += x
            t.append(s)
        ensure(t[-1] == 0, "vanishing value")
        return Poly(t[:-1], self.d)

    def positive(self):
        # Power bound after recentering each of 16 subintervals, bisect further if needed.
        a = self.a
        n = len(a) - 1

        def prove(left, den):
            r = [a[-1]]
            d = 1
            for c in reversed(a[:-1]):
                d *= den
                r = (
                    [left * r[0] + d * c]
                    + [x + left * y for x, y in pairwise(r)]
                    + [r[-1]]
                )
            if r[0] + sum(min(v, 0) for v in r[1:]) >= 0:
                return
            ensure(r[0] >= 0 and sum(r) >= 0 and den < 2**35, ("price sign", left, den))
            prove(2 * left, 2 * den)
            prove(2 * left + 1, 2 * den)

        if n < 1:
            ensure(a[0] >= 0, "constant lower price")
        else:
            for j in range(16):
                prove(j, 16)


def table():
    x = Poly([0, 1])
    p = Poly([1])
    q = x
    k = Poly([0])
    for n in range(1, 12):
        if n % 2:
            k += q * ((2 * n + 1) * SIG[n // 2])
        p, q = q, ((2 * n + 1) * x * q - n * p) * Q(1, n + 1)
    ensure(len(k.a) == 12 and not any(k.a[::2]), "odd kernel")
    out = []
    for m in range(12):
        H = [[Q(0) for _ in range(6)] for _ in range(6)]
        for n in range(1, 12, 2):
            for s in range(m, n + 1, 2):
                start = (n - s) // 2
                v = [0] * start + [
                    (-1) ** j * comb(s // 2, j) for j in range(s // 2 + 1)
                ]
                c = Q(k.a[n] * comb(n, s) * comb(s, (s - m) // 2), k.d * 2**s)
                for i, a in enumerate(v):
                    for j, b in enumerate(v):
                        H[i][j] += c * a * b
        out.append(H)
    field = [sum(v * Q(1, 2 * j + 2) for j, v in enumerate(row)) for row in out[0]]
    ensure(
        sum(v * Q(1, 2 * j + 2) for j, v in enumerate(field))
        == Q(36280087644741, 52428800000000),
        "pole score",
    )
    return out, field


class Grid:
    def __init__(self, p):
        a = [Q(z, DEC) for z in p["knots"]]
        self.n = len(a) + 1
        self.ends = list(pairwise(a))
        ensure(
            a[0] == 0 and a[-1] == 1 and all(l < h for l, h in self.ends), "span order"
        )
        links = list(pairwise([Q(0), *a, Q(1)]))
        self.z = [(l + h) / (1 + l * h) for l, h in links]
        self.r = [(1 - l * h) / (1 + l * h) for l, h in links]
        self.pieces = []
        u = Poly([0, 1])
        for i, (l, h) in enumerate(self.ends):
            left = a[max(0, i - 1)]
            right = a[min(len(a) - 1, i + 2)]
            t = h - (h - l) * u
            D = 1 + t * t
            a0 = (h - l) * (1 + l * left) / (h - left) * u**2
            a2 = (h - l) * (1 + h * right) / (right - l) * (1 - u) ** 2
            piece = [a0, D - a0 - a2, a2]
            ensure(
                (
                    sum(f * v for f, v in zip(self.z[i : i + 3], piece, strict=True))
                    - 2 * t
                ).zero(),
                "height identity",
            )
            ensure(
                (
                    sum(f * v for f, v in zip(self.r[i : i + 3], piece, strict=True))
                    - (1 - t * t)
                ).zero(),
                "radius identity",
            )
            for b in piece:
                A, B, C = b.a + [0] * (3 - len(b.a))
                ensure(min(A, 2 * A + B, A + B + C) >= 0, "spline positivity")
            self.pieces.append(piece)


def weight_part(l, h, p, unit, terms):
    # Upper polynomial for (1+t*t)^(-p), before division by (1+h*h)^p
    # t=h-(h-l)u, u on [0,1]. Horner with coefficientwise ceilings.
    r = (h * h - l * l) / (1 + h * h)
    ensure(r <= Q(1, 5) and 2 * (p + terms + 1) * r < terms + 2, "tail factor")
    c = (h - l) * 2 * h / (1 + h * h)
    e = -((h - l) ** 2) / (1 + h * h)
    k = lcm(c.denominator, e.denominator)
    a = int(c * k)
    b = int(e * k)
    y = [unit * comb(p + terms - 1, terms)]
    for j in reversed(range(terms)):
        x = [0] * (len(y) + 2)
        for m, v in enumerate(y):
            x[m + 1] += v * a
            x[m + 2] += v * b
        y = [updiv(w, k) for w in x]
        y[0] = unit * comb(p + j - 1, j)
    y[0] += upper(unit * 2 * comb(p + terms, terms + 1) * r ** (terms + 1))
    return y


@lru_cache(None)
def weights(l, h):
    # Upper density for the Gram after all components are put over (1+t*t)^13.
    y = weight_part(l, h, 27, UNIT, 119)
    if l:
        r = (h - l) / h
        ensure(r <= Q(3, 5), "geometric ratio")
        x = y[:]
        for _ in range(256):
            a = [0] + [updiv(v * r.numerator, r.denominator) for v in x]
            for j, b in enumerate(y):
                a[j] += b
            x = a
        x[0] += upper(sum(map(abs, y)) * r**257 / (1 - r))
    else:
        x = Poly(y) * (1 - Poly([0, 1]))
        ensure(x.d == 1, "integer density")
        x = x.a
    t = h - (h - l) * Poly([0, 1])
    z = Poly(x) * (1 - t * t) * ((h - l) / h / (1 + h * h) ** 27)
    f = [updiv(c, z.d) for c in z.a]
    return [sum(u // (1 + i + j) for i, u in enumerate(f)) for j in range(101)], len(f)


def projection(p, g):
    _, F = table()
    n = g.n
    h0 = [0] * 12
    h1 = h0[:]
    h1[0] = 1
    h1[6] = Q(p["velocity"][0][0], DEC)
    result = []
    for _ in range(2):
        result.append([[0] * (n + 11) for i in range(n + 11)])
    tax = Q(p["tax"], DEC)
    allcost = Q(p["whole"] + p["tax"], DEC)
    last = None
    for j, ((l, h), B, coeff) in enumerate(
        zip(g.ends, g.pieces, p["velocity"], strict=True)
    ):
        u = Poly([0, 1])
        t = h - (h - l) * u
        Z = 2 * t
        R = 1 - t**2
        D = 1 + t**2
        if last is not None:
            ensure(coeff[0] == last, "joined velocity")
        last = coeff[-1]
        d = len(coeff) - 1
        ensure(0 < d <= 22, "polynomial length")
        v = sum(
            (1 - u) ** i * u ** (d - i) * Q(comb(d, i) * c, DEC)
            for i, c in enumerate(coeff)
        )
        dv = (D**2 - 3 * Z**2) * v - D * Z * R * v.derivative() * (Q(1, 2) / (h - l))
        splines = [Poly([0]) for _ in range(n)]
        splines[j : j + 3] = B
        P = (
            sum(b * Q(a, DEC) for b, a in zip(splines, p["price"], strict=True))
            + Z * allcost
        )
        if j == 0:
            P0 = Poly(weight_part(l, h, 3, UNIT, 40), UNIT) * (1 / (1 + h * h) ** 3)
            # derivative of z(t) times b0
            edge = (P0 * R * B[0] * (2 * (h - l))).upper_integral()
            P += B[0] * edge * Q(p["edge"], DEC)
        b0 = splines[0] * D**12
        linear = [b * D**12 for b in splines[1:]]
        W, err = weights(l, h)
        for m, y0 in enumerate((h0, h1)):
            raw = []
            more = []
            for k in range(6):
                exponent = 2 * k + 1 - m
                q = Z**exponent * R**m * D ** (10 - 2 * k)
                raw.append(q * D**2)
                more.append(q * (dv + v * (exponent * R**2 - m * Z**2)))
            if not m:
                gap = (
                    sum((a + b) * r for a, b, r in zip(raw, more, F, strict=True))
                    - P * D**12
                )
                if j == 0:
                    gap = gap.deflate()
                gap.positive()
            basis = linear + [a - b0 * r for a, r in zip(raw + more, y0, strict=True)]
            if not l:
                basis = [a.deflate() for a in basis]
            norm = max(Q(sum(map(abs, z.a)), z.d) for z in basis)
            ensure(norm**2 * err * SCALE < UNIT * tax, "Gram precision")
            width = max(len(p.a) for p in basis)
            ensure(2 * width - 1 <= len(W), "Gram polynomial length")
            for i, A0 in enumerate(basis):
                if A0.zero():
                    continue
                z = [
                    sum(c * W[idx + r] for idx, c in enumerate(A0.a))
                    for r in range(width)
                ]
                for k, Y in enumerate(basis[: i + 1]):
                    if Y.zero():
                        continue
                    value = sum(c * r for c, r in zip(Y.a, z))
                    value = (
                        value
                        * SCALE
                        * tax.denominator
                        // (UNIT * tax.numerator * A0.d * Y.d)
                    )
                    result[m][i][k] += value
                    if i != k:
                        result[m][k][i] += value
    for R in result:
        for i, row in enumerate(R):
            row[i] += 2 * len(R) * len(g.ends)
    return result, (h0, h1)
