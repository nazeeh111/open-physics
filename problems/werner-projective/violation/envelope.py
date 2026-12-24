"""Dyadic support bounds and independently enclosed angular coefficients."""

from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

from alternate import DEC, Poly, ensure, updiv, upper, weight_part

CELL = 1 << 36
PR = 1 << 188


def zones(a, b, c):
    # Exact quadratic Bernstein subdivision. All endpoints lie on the same dyadic grid.
    work = [(0, CELL, 2 * a, 2 * a + b, 2 * (a + b + c))]
    pieces = []
    extra = 0
    while work:
        i, j, x, y, z = work.pop()
        if max(x, y, z) <= 0:
            continue
        if min(x, y, z) >= 0:
            if pieces and pieces[-1][1] == i:
                pieces[-1] = (pieces[-1][0], j)
            else:
                pieces.append((i, j))
            continue
        if j - i == 1:
            extra += max(0, x, y, z)
            continue
        k = (i + j) // 2
        middle = x + 2 * y + z
        work.extend(
            [(k, j, middle, 2 * (y + z), 4 * z), (i, k, 4 * x, 2 * (x + y), middle)]
        )
    return pieces, extra


class Span:
    def __init__(self, l, h):
        self.gap = h - l
        p = Poly(weight_part(l, h, 3, PR, 88), PR)
        y = Poly([0, 1])
        t = h - (h - l) * y
        a = p * (2 * (h - l) / (1 + h * h) ** 3) * (1 - t * t)
        self.row = [updiv(x * PR, a.d) for x in a.a]
        self.err = 4 * len(self.row) + 10
        self.values = {}

    def primitives(self, i):
        if i not in self.values:
            f = []
            for j in range(3):
                a = 0
                for k in reversed(range(len(self.row))):
                    a = ((a + self.row[k] // (k + 1 + j)) * i) >> 36
                for _ in range(j):
                    a = a * i >> 36
                f.append(a)
            self.values[i] = f
        return self.values[i]

    def cost(self, coeff, d):
        runs, h = zones(*coeff)
        a = 0
        for l, r in runs:
            x = self.primitives(l)
            y = self.primitives(r)
            a += sum(
                c * (u - v) for u, v, c in zip(y, x, coeff, strict=True)
            ) + self.err * sum(map(abs, coeff))
        # The actual density in the discarded intervals never exceeds twice the span width.
        if h:
            a += upper(self.gap * h * PR / CELL**3)
        return max(0, Q(a, d * PR))


def rows(data, g):
    n = g.n
    w = data["weights"]
    scales = 10**29
    a = [0] * n
    mass = [Q(0)] * n
    for j, ((l, h), b) in enumerate(zip(g.ends, g.pieces, strict=True)):
        m = Span(l, h)
        den = lcm(*(u.d * w[i + j] for i, u in enumerate(b)))
        coeff = []
        for i, u in enumerate(b):
            k = den // (u.d * w[i + j])
            v = [q * k for q in u.a] + [0] * (3 - len(u.a))
            mass[i + j] += m.cost(v, den) * DEC
            coeff.append(v)
        for i, row in enumerate(data["rows"]):
            for plane in row:
                for lag in plane:
                    u, v, t = lag[j : j + 3]
                    if not (u or v or t):
                        continue
                    q = [u * x + v * y + t * z for x, y, z in zip(*coeff, strict=True)]
                    a[i] += upper(m.cost(q, den) * scales)
    ensure(all(0 < w <= 1 for w in mass), "total basis mass")
    for x, y in zip(a, data["ceiling"], strict=True):
        ensure(x * DEC <= y * scales, ("row upper sum", x, y))
    return a


def cosine_poly(x, n):
    a = 1
    b = x
    for j in range(2, n + 1):
        a, b = b, 2 * b * x - a
    return b


@lru_cache(None)
def circle(P):
    ensure(P % 4 == 0 and 24 <= P <= 120, "angle period")
    n = P // 4
    # Largest root of T_n. The bracket excludes the next root since
    # 72/P^2 <= 1-cos(6 pi/P), whereas 1-cos(2 pi/P) <= 20/P^2.
    lo = Q(1) - Q(32, P * P)
    hi = Q(1)
    ensure(cosine_poly(lo, n) < 0, "largest-root bracket")
    for _ in range(190):
        y = (lo + hi) / 2
        if cosine_poly(y, n) < 0:
            lo = y
        else:
            hi = y
    x = (lo + hi) / 2
    m = 10**45
    ensure(P * P * (hi - lo) * m < 1, "Chebyshev derivative")
    a = 1
    b = x
    c = [m]
    for i in range(1, P):
        c.append((b * m) // 1)
        a, b = b, 2 * b * x - a
    # pi = 4 (atan(1/2)+atan(1/3))
    z = 4 * sum(
        Q((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for d in [2, 3] for i in range(83)
    )
    ensure(8 * m < 167 * 2**167, "pi tail")
    # cos error below 2/m. The sinc square formula uses argument >=1/20.
    v = [m] + [((m - c[j]) * P * P / (2 * j * j * z * z)) // 1 for j in range(1, P)]
    ensure(6 * 20**3 + 4 * 20**2 < 1000000, "propagated error")
    return c, v, m


def components(data, g):
    n = g.n
    P = data["period"]
    z = [[[[0] * P for k in range(n)] for j in range(n)] for s in range(2)]
    # Keep the two oriented lag polynomials separate until the last step.
    for i, charges in enumerate(data["rows"]):
        for f, x in enumerate(charges):
            for j, values in enumerate(x):
                for k, t in enumerate(values):
                    z[f][i][k][j] += t
    budget = data["ceiling"][:]
    for i, j, k, b, e, l, r, u in data["triangles"]:
        ensure(0 <= min(i, j, k) and max(i, j, k) < n and u > 0, "cut encoding")
        ensure(0 <= l < P and 0 <= r < P and b in [0, 1] and e in [0, 1], "cut indices")
        z[b][i][j][l] += u
        z[e][i][k][r] += u
        z[int(b != e)][k][j][(l - r) % P] -= u
        budget[i] += u
    c, v, unit = circle(P)
    w = data["weights"]
    for Z in z:
        for i in range(n):
            for j in range(n):
                ensure(
                    sum(map(abs, Z[i][j])) * DEC <= 10**7 * w[i] * w[j], "angular mass"
                )
    ensure(unit > 10**7 * 10**6 * 10**28, "angular precision")
    for r in range(P):
        # The high residue tests deliberately include all negative representatives.
        cs = [c[r * j % P] for j in range(P)]
        out = []
        for eps in [1, -1]:
            F = [[Q(0)] * n for _ in range(n)]
            for j in range(n):
                for k in range(j + 1):
                    x1, x2 = z[0][j][k], z[0][k][j]
                    x3, x4 = z[1][j][k], z[1][k][j]
                    b = sum(
                        a * (f + g + eps * (h1 + h2))
                        for a, f, g, h1, h2 in zip(cs, x1, x2, x3, x4, strict=True)
                    )
                    F[j][k] = F[k][j] = Q(DEC * v[r] * b, 2 * unit**2 * w[j] * w[k])
            out.append(F)
        yield r, out, budget
