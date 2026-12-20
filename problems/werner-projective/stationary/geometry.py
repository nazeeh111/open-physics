"""Rational chart, radial price and associated Legendre data."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise
from math import comb, factorial, lcm

ODD = tuple(range(1, 12, 2))
LAM = tuple(
    F(a, 10**8) for a in [100000000, -67987023, 49052272, -25632610, 9223060, -1777802]
)
S = 10**18
U = (1, 0, 1)
V = (1, 0, -1)
Z = (0, 2)


def require(cond, detail):
    if not cond:
        raise ValueError(detail)


def add(*terms):
    out = [F(0)] * max(map(len, terms))
    for v in terms:
        for j, c in enumerate(v):
            out[j] += c
    return out


def sub(a, b):
    return add(a, scale(b, -1))


def scale(a, c):
    return [x * c for x in a]


def mul(*terms):
    z = [1]
    for a in terms:
        t = [0] * (len(z) + len(a) - 1)
        for j, b in enumerate(a):
            if b:
                for i, c in enumerate(z):
                    if c:
                        t[i + j] += c * b
        z = t
    return z


def powp(p, n):
    return mul(*([p] * n))


@lru_cache(None)
def up(n):
    require(n >= 0, "negative exponent")
    return tuple(powp(U, n))


def diff(a):
    return [j * a[j] for j in range(1, len(a))] or [0]


def val(a, x):
    y = 0
    for c in reversed(a):
        y = y * x + c
    return y


def homogenize(a, N):
    # (1+t^2)^N a(2t/(1+t^2))
    return add(*(scale(mul(powp(Z, i), up(N - i)), c) for i, c in enumerate(a) if c))


def integer(a):
    d = lcm(*(v.denominator for v in a))
    return [v.numerator * (d // v.denominator) for v in a], d


def bern(a, n=None):
    if n is None:
        n = len(a) - 1
    c, d = integer(a)
    common = lcm(*(comb(n, i) for i in range(len(c))))
    w = [x * (common // comb(n, j)) for j, x in enumerate(c)]
    out = []
    for _ in range(n + 1):
        out.append(F(w[0], d * common))
        w = [x + y for x, y in pairwise(w)] + [w[-1]]
    return out


def frombern(a, lo, hi):
    n = len(a) - 1
    return scale(
        add(
            *(
                scale(mul(powp([-lo, 1], i), powp([hi, -1], n - i)), comb(n, i) * x)
                for i, x in enumerate(a)
            )
        ),
        1 / (hi - lo) ** n,
    )


def on_interval(poly, lo, hi):
    a, d = integer(poly)
    s = lcm(lo.denominator, hi.denominator)
    u = int(s * lo)
    v = int(s * hi) - u
    z = [a[-1]]
    b = 1
    for c in reversed(a[:-1]):
        b *= s
        z = [u * z[0] + c * b] + [r * v + t * u for r, t in pairwise(z)] + [z[-1] * v]
    return [F(x, d * b) for x in z]


def legendre(n):
    row = [0] * (n + 1)
    for i in range(n // 2 + 1):
        row[n - 2 * i] = F((-1) ** i * comb(n, i) * comb(2 * n - 2 * i, n), 2**n)
    return row


POLY = tuple(legendre(n) for n in ODD)
HEM = [sum(F(u, i + 1) for i, u in enumerate(p)) for p in POLY]
FIELD = add(
    *(
        scale(p, (2 * n + 1) * v * h)
        for n, v, h, p in zip(ODD, LAM, HEM, POLY, strict=True)
    )
)
HEIGHT = sum(F(x, j + 1) for j, x in enumerate(FIELD))


def coord(n, m):
    p = legendre(n)
    for _ in range(m):
        p = diff(p)
    p = mul(p, powp(V, m // 2))
    a = [F(0)] * 6
    for j in reversed(range(6)):
        q = POLY[j] if m % 2 == 0 else scale(diff(POLY[j]), F(-1, ODD[j]))
        a[j] = (F(p[len(q) - 1]) / q[-1]) if len(p) >= len(q) else F(0)
        p = sub(p, scale(q, a[j]))
    require(not any(p), "change of basis")
    return a


def channels():
    out = []
    for m in range(12):
        b = [[F(0)] * 6 for i in range(6)]
        for n, s in zip(ODD, LAM, strict=True):
            if n < m:
                continue
            x = coord(n, m)
            fac = s * (2 * n + 1) * F(factorial(n - m), factorial(n + m))
            for i in range(6):
                for j in range(6):
                    b[i][j] += x[i] * x[j] * fac
        out.append(b)
    return out


class Chart:
    def __init__(self, knots):
        self.nodes = [F(t, S) for t in knots]
        require(
            self.nodes[0] == 0
            and self.nodes[-1] == 1
            and all(a < b for a, b in pairwise(self.nodes)),
            "knots",
        )
        self.n = n = len(knots) + 1
        a = [F(0), F(0), *self.nodes, F(1), F(1)]
        w = [1 + x * y for x, y in pairwise(a[1 : n + 2])]
        self.z = [(a[i + 1] + a[i + 2]) / w[i] for i in range(n)]
        self.r = [(1 - a[i + 1] * a[i + 2]) / w[i] for i in range(n)]
        panels = []
        for j in range(n - 2):
            B = [[int(i == j + 2)] for i in range(n + 2)]
            for k in (1, 2):
                q = []
                for i in range(len(B) - 1):
                    y = [[0, 0, 0]]
                    if a[i + k] > a[i]:
                        y.append(scale(mul(B[i], [-a[i], 1]), 1 / (a[i + k] - a[i])))
                    if a[i + k + 1] > a[i + 1]:
                        y.append(
                            scale(
                                mul(B[i + 1], [a[i + k + 1], -1]),
                                1 / (a[i + k + 1] - a[i + 1]),
                            )
                        )
                    q.append(add(*y)[: k + 1])
                B = q
            B = [scale(b, w[i]) for i, b in enumerate(B)]
            require(add(*B) == list(U), "partition of unity")
            require(
                add(*(scale(b, z) for b, z in zip(B, self.z, strict=True)))
                == [0, 2, 0],
                "height",
            )
            require(
                add(*(scale(b, r) for b, r in zip(B, self.r, strict=True))) == list(V),
                "radius",
            )
            panels.append(B)
        self.p = panels
        self.ends = list(pairwise(self.nodes))
        require(
            all(
                val(a, x) == val(b, x)
                for (a0, b0), x in zip(pairwise(panels), self.nodes[1:-1], strict=True)
                for a, b in zip(a0, b0, strict=True)
            ),
            "continuity",
        )


def force(poly):
    # v=z(1-z^2)P(t). Return v' in denominator (1+t^2)^2.
    return add(
        mul(poly, sub(up(2), scale(powp(Z, 2), 3))), mul([0, 1], V, diff(poly), U)
    )


def charge(chart, prices, tax, drop, edge, vcoeff):
    # All latitudes, including zero. Check a polynomial lower bound on the price.
    require(len(prices) == chart.n and len(vcoeff) == len(chart.p), "flow sizes")
    require(tax > 0 and drop >= 0 and edge >= 0 and prices[0] == 0, "energy prices")
    bound = None
    h = FIELD[1:]
    B = homogenize(h, 10)
    C = homogenize(diff(FIELD), 10)
    require(min(bern(h[::2])) > 0, "field lower bound")
    for c, (lo, hi), p in zip(vcoeff, chart.ends, chart.p, strict=True):
        if bound is not None:
            require(c[0] == bound, "velocity at knot")
        bound = c[-1]
        v = frombern([F(i, S) for i in c], lo, hi)
        dv = force(v)
        # [F+(vF)'] / z, with denominator (1+t^2)^12
        g = add(mul(B, add(up(2), dv)), mul(powp(V, 2), v, C))
        cost = add(
            scale(Z, drop + tax), *(scale(a, d) for a, d in zip(p, prices, strict=True))
        )
        if lo == 0:
            require(hi <= F(1, 5), "first interval")
            # For t>=0 the even Taylor truncation of (1+t^2)^(-3) is an upper bound.
            taylor = [0] * 33
            for j in range(17):
                taylor[2 * j] = (-1) ** j * comb(j + 2, 2)
            q = mul(scale(p[0], 2), V, taylor)
            cum = [0] + [F(u, j + 1) for j, u in enumerate(q)]
            cost = add(cost, scale(mul(p[0], cum), edge))
        else:
            require(not any(p[0]), "edge support")
        gap = sub(mul(Z, g), mul(up(12), cost))
        require(min(bern(on_interval(gap, lo, hi))) >= 0, ("radial price", lo))
        yield v, dv


def columns(chart, i, v, dv, b):
    # Components divided by (1+t^2)^13. Subtract the value at zero times b_0.
    a = chart.p[i]
    out = [mul(q, up(12)) for q in a[1:]]
    initial = []
    for n, p in zip(ODD, POLY, strict=True):
        if b:
            q = scale(mul(V, homogenize(diff(p), n - 1)), F(-1, n))
            dq = scale(mul(powp(Z, 2), q), -1)
            if n >= 3:
                dq = add(
                    dq,
                    scale(
                        mul(Z, powp(V, 3), homogenize(diff(diff(p)), n - 2)), F(-1, n)
                    ),
                )
        else:
            q = homogenize(p, n)
            dq = mul(Z, powp(V, 2), homogenize(diff(p), n - 1))
        u = mul(q, up(13 - n))
        y = mul(up(11 - n), add(mul(dv, q), mul(v, dq)))
        initial.append((u, y))
    pairs = [u for u, y in initial] + [y for u, y in initial]
    for u in pairs:
        out.append(sub(u, scale(mul(a[0], up(12)), u[0])))
    if i == 0:
        require(all(x[0] == 0 for x in out), "regularity at origin")
    return out, [y[0] for y in pairs]
