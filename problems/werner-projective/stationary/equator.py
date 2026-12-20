"""Bounds near the two hemispheres. All enclosures use integers and rationals."""

from fractions import Fraction as Q
from itertools import pairwise
from math import comb, isqrt, lcm

from alternate import table
from graph import arrays, grade
from secant import require, vertices
from spectral import positive

E = 10**18
MONEY = 10**10
N = 28
HIGH = Q(1, 125)
LOW = Q(1, 500)
GOALS = (Q(115, 10**7), Q(64, 10**9))
HEIGHT = Q(36280087644741, 52428800000000)


def ceil(x):
    return -(-x.numerator // x.denominator)


def bound(x):
    return ceil(E * x)


def root(x):
    require(x >= 0, "negative radicand")
    return Q(1 + isqrt((x * E**2) // 1), E) if x else Q(0)


def divide(a, b):
    return -(-a // b)


def scale_sqrt(a, b):
    require(a >= 0 and b > 0, "radicand")
    return 1 + isqrt((a * E * E) // (b * b)) if a else 0


def even_price(C, J):
    # Restrict the equatorial operator to the seventh negative mode
    # and the other noncritical modes.
    for m in range(1, 12, 2):
        for q in (1, -1):
            if (m, q) in [(3, -1), (5, 1)]:
                continue
            cap = Q(662 if (m, q) == (7, -1) else 290, 1000)
            u = 12 if m == 1 and q == 1 else m
            require(q * C[u][0][0] < cap, "equator eigenvalue")
    require(J[2][0] <= Q(740, 1000) and J[1][1] <= Q(5576, 1000), "quadratic Taylor")
    require(Q(471, 1000) < C[7][2][0] < Q(472, 1000), "seventh slope")
    a, b, c = (C[m][1][1] for m in [2, 4, 10])
    require(max(-a, b + c) <= Q(298, 100), "eigenvalue on seventh mode")
    require(max(a * a, b * b + c * c) < 4 * Q(238, 100) ** 2, "coupling")
    require(Q(4600 - 740 - 472, 1000) ** 2 > 2 * Q(238, 100) ** 2, "cross constant")


def split(a):
    x = list(a)
    lo = []
    hi = []
    while x:
        lo.append(x[0])
        hi.append(x[-1])
        x = [(a + b) / 2 for a, b in pairwise(x)]
    return lo, hi[::-1]


def subdivide(a, k):
    if not k:
        yield a
        return
    for b in split(a):
        yield from subdivide(b, k - 1)


def energy_upper(cost, cap):
    # Convert x^j t^i (1-t)^(j-i) to a tensor Bernstein polynomial
    # with both degrees seven, where x=R^2 and t=a^2/R^2.
    rows = []
    for l in range(8):
        a = [Q(0)]
        for j, u in enumerate(cost, 1):
            a.append(
                sum(
                    t * comb(7 - j, l - i)
                    for i, t in enumerate(u)
                    if 0 <= l - i <= 7 - j
                )
                * cap**j
                / comb(7, l)
            )
        rows.append(
            [
                sum(a[j] * comb(k, j) / comb(7, j) for j in range(k + 1))
                for k in range(8)
            ]
        )
    return tensor(rows)


def tensor(rows):
    largest = Q(0)
    refined = [[v for x in subdivide(r, 3) for v in x] for r in rows]
    for row in zip(*refined, strict=True):
        for part in subdivide(row, 2):
            largest = max(largest, *part)
    return largest


class Estimates:
    def __init__(self):
        kernel, field = table()
        self.field = field
        B, _, D, C, J = arrays(kernel, field, N)
        self.B = B
        self.J = J
        self.pre = D
        even_price(C, J)
        self.limit = max(sum(abs(v) for row in M for v in row) for M in B)
        self.collar = root(4 * HIGH)
        v = self.collar
        require(v < Q(18, 100), "collar")
        # The largest omitted power of either degree is bounded by a geometric sum.
        self.pad = Q(1, 10**10)
        require(120 * self.limit * v**N / (1 - v) < self.pad, "single-variable series")
        self.hess = [sum(J[i][k - i] for i in range(k + 1)) for k in range(N)]
        self.curve = [
            sum(J[i][k - i] / Q(k - i + 1) for i in range(k + 1)) for k in range(N)
        ]
        require(self.tail(v) < self.pad, "double series")
        self.cost = []
        self.sizes = [[], []]
        for d in range(1, 14, 2):
            g, z = grade(d, C, field)
            self.cost.append(g)
            for m, zz in enumerate(z):
                require(all(isinstance(t, Q) for t in zz), "norm arithmetic")
                self.sizes[m].append(
                    root(max(u / comb(d, j) for j, u in enumerate(zz)))
                )
        lo = self.fixed()
        u = self.upper(HIGH)
        v = self.upper(LOW)
        require(lo > Q(245, 10**9), "fifth moment graph")
        require(u < Q(6, 10**7) and v < Q(18, 10**8), "graph upper")
        require(HEIGHT + u + GOALS[0] < Q(692, 1000), "small interval")
        require(v + GOALS[1] < lo, "absolute maximum")
        print(
            "Graph lower and upper gains in units of 1e-12",
            lo * 10**12 // 1,
            ceil(u * 10**12),
            ceil(v * 10**12),
            flush=True,
        )

    def tail(self, r):
        return self.limit * r**N * (N + 1 - N * r) / (1 - r) ** 2

    def rem(self, r):
        # Uniform bound for one component of the boundary field after degree 13
        return r * (sum(self.curve[k] * r**k for k in range(14, N)) + self.tail(r))

    def fixed(self):
        r = Q(2, 25)
        return (
            sum(v[0] * r ** (2 * j) for j, v in enumerate(self.cost, 1))
            - r * self.rem(r) / 8
        )

    def upper(self, S):
        r = root(4 * S)
        return energy_upper(self.cost, 2 * S) + r * self.rem(r) / 8


class Cell:
    def __init__(self, m, S, i, n, ib, goal):
        require(type(ib) is int and ib > 0, "coercivity price")
        b = ib * (E // 1000)
        self.beta = b
        R = root(2 * S * (i + 1) / n)
        r = root(4 * S * (i + 1) / n)
        d = S * (n - i) / n
        self.num = d.numerator
        self.den = d.denominator
        h = sum(m.hess[k] * r**k for k in range(4, N)) + m.tail(r)
        self.x = b - bound(Q(662, 1000) + Q(14, 100) * r * r + h / 4)
        self.y = b - bound(Q(29, 100) + Q(706, 100) * r * r + h)
        self.k = bound(Q(23, 10) * r * r + h / 2)
        self.det = 2 * (self.x * self.y - self.k**2)
        require(self.x > 0 and self.det > 0, ("coercivity", S, i))
        self.p, self.q = [
            bound(
                sum(u * R ** (2 * j + 1) for j, u in enumerate(row))
                + root(Q(2)) * m.rem(r)
            )
            for row in m.sizes
        ]
        self.goal = goal * E
        require(self.goal.denominator == 1, "goal grid")
        self.goal = self.goal.numerator
        require(self.loss(self.p, self.q) < self.goal * self.det, ("zero mass", S, i))
        self.multi = [bound(R), bound(R * R)] + [
            bound(r ** (k + 1) / (k + 1)) for k in range(2, N)
        ]
        self.w = [bound(r**k) for k in range(N)]
        self.add = bound(m.pad)
        self.index = (S, i)

    def loss(self, u, v):
        return self.y * u * u + 2 * self.k * u * v + self.x * v * v

    def test(self, row):
        field, price, a, p, q = row
        s = self.num
        t = self.den
        foo = self.add + divide(
            sum(x * y for x, y in zip(a, self.multi, strict=True)), E
        )
        u = self.p * t + s * (
            self.add + divide(sum(x * y for x, y in zip(p, self.w, strict=True)), E)
        )
        v = self.q * t + s * (
            self.add + divide(sum(x * y for x, y in zip(q, self.w, strict=True)), E)
        )
        target = self.goal * t * t + s * ((field - foo - self.beta) * t - price * s)
        z = target * self.det - self.loss(u, v)
        require(z > 0, ("positive mass", self.index))
        return z // (self.det * t * t)


def prices(m, mat):
    require(len(mat) == 13, "13 matrices")
    a = m.B
    scaled = [(a[i], 1 if i == 0 else 2) for i in range(0, 12, 2)] + [
        (a[i], 2) for i in range(1, 12, 2)
    ]
    scaled.append(
        (
            [
                [v - u for v, u in zip(x, y, strict=True)]
                for x, y in zip(a[1], a[12], strict=True)
            ],
            2,
        )
    )
    for idx, (P, (A, k)) in enumerate(zip(mat, scaled, strict=True)):
        require(
            len(P) == 6
            and all(len(row) == 6 and all(type(x) is int for x in row) for row in P),
            "matrix shape",
        )
        for sign in (-1, 1):
            Z = [
                [Q(p, MONEY) + sign * k * t for p, t in zip(row, q, strict=True)]
                for row, q in zip(P, A, strict=True)
            ]
            d = lcm(*(v.denominator for r in Z for v in r))
            positive(
                [[int(v * d * E) for v in r] for r in Z], ("secanthull", idx, sign)
            )
    return [
        [[sum(q[i][j] for q in group) for j in range(6)] for i in range(6)]
        for group in (mat[:6], mat[6:])
    ]


def charge(X, G):
    return sum(
        u * v * w
        for u, row in zip(X, G, strict=True)
        for v, w in zip(X, row, strict=True)
    )


def setup(m, P):
    G = lcm(
        *(v.denominator for M in m.pre for row in M for v in row),
        *(x.denominator for x in m.field),
    )
    I = [[[int(x * G) for x in row] for row in M] for M in m.pre]
    F = [int(x * G) for x in m.field]

    def prop(vertex):
        h = vertex[0]
        x, y = vertex[1:7], vertex[7:]
        require(max(map(abs, x + y)) <= 20 * h, "secant size")
        den = h * G
        price = divide(E * (charge(x, P[0]) + charge(y, P[1])), 4 * MONEY * h * h)
        field = E * sum(k * v for k, v in zip(x, F, strict=True)) // den
        d = [
            [
                sum(
                    k * v
                    for k, v in zip(
                        row, x if m % 2 == 0 and m != 12 else y, strict=True
                    )
                )
                for row in M
            ]
            for m, M in enumerate(I)
        ]
        oe = []
        up = []
        uq = []
        for k, b in enumerate(zip(*d, strict=True)):
            a = list(map(abs, b))
            g = 2 * sum(v * v for v in b) - a[0] ** 2 - a[1] ** 2 - a[12] ** 2
            if k == 0:
                oe.append(scale_sqrt(a[3] ** 2 + a[5] ** 2, den))
                up.append(divide(E * a[7], den))
                uq.append(scale_sqrt(g - a[3] ** 2 - a[5] ** 2 - a[7] ** 2, den))
            elif k == 1:
                oe.append(divide(E * (a[0] + max(a[6], a[10]) + a[2] + a[8]), 4 * den))
                up.append(scale_sqrt(2 * ((a[4] + a[10]) ** 2 + a[2] ** 2), 4 * den))
                z = [b[abs(j)] for j in range(-10, 11, 2)]

                def corr(r, z=z):
                    return abs(sum(a * t for a, t in zip(z, z[r // 2 :])))

                u = max(corr(6), corr(10)) + corr(2) + corr(8)
                uq.append(scale_sqrt(min(4 * g, g + u), 2 * den))
            else:
                oe.append(divide(E * max(a), den))
                z = scale_sqrt(g, den)
                up.append((z + 1) // 2)
                uq.append(z)
        return field, price, oe, up, uq

    return prop


def run(data):
    require((data["origin"], data["parts"]) == (92, 4), "grid")
    require(Q(2 * 92 * 1000, 1000**2 + 92**2) ** 2 > 4 * HIGH, "graph coverage")
    m = Estimates()
    P = prices(m, data["matrices"])
    prop = setup(m, P)
    cells = [
        Cell(m, s, i, len(row), b, goal)
        for row, s, goal in zip(data["tests"], (HIGH, LOW), GOALS, strict=True)
        for i, b in enumerate(row)
    ]
    require([len(r) for r in data["tests"]] == [96, 12], "cells")
    worst = E
    count = 0
    for vertex in vertices(data["origin"], 1000, data["parts"]):
        a = prop(vertex)
        for cell in cells:
            worst = min(worst, cell.test(a))
        count += 1
    require(count == 1936, "all secants")
    print(
        "Boundary cells",
        len(cells),
        "secants",
        count,
        "minimum slack in 1e-18",
        worst,
        flush=True,
    )
