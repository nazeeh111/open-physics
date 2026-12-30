"""Affine matrices for the local test. All coefficients are rational."""

import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "strategy"))
import exact
from exact import player, require
from optimize import local


def combine(x, y, k=1):
    row = dict(x)
    for i, c in y.items():
        value = row.get(i, 0) + k * c
        if value:
            row[i] = value
        else:
            row.pop(i, None)
    return row


def times(k, row):
    return {i: k * x for i, x in row.items()} if k else {}


class Entry:
    """A complex affine expression. Index 0 denotes 1 and index 1 the visibility."""

    def __init__(self, re=None, im=None):
        self.re, self.im = re or {}, im or {}

    def __add__(self, z):
        return Entry(combine(self.re, z.re), combine(self.im, z.im))

    def __sub__(self, z):
        return Entry(combine(self.re, z.re, -1), combine(self.im, z.im, -1))

    def __neg__(self):
        return self.scale(-1)

    def bar(self):
        return Entry(self.re, times(-1, self.im))

    def scale(self, k):
        return Entry(times(k, self.re), times(k, self.im))

    def turn(self):
        return Entry(times(-1, self.im), self.re)


class Matrix:
    def __init__(self, n, cell):
        self.n = n
        self.v = [[cell(i, j) for j in range(n)] for i in range(n)]

    def __add__(self, y):
        return Matrix(self.n, lambda i, j: self.v[i][j] + y.v[i][j])

    def __sub__(self, y):
        return Matrix(self.n, lambda i, j: self.v[i][j] - y.v[i][j])

    def adj(self):
        return Matrix(self.n, lambda i, j: self.v[j][i].bar())

    def scale(self, q):
        return Matrix(self.n, lambda i, j: self.v[i][j].scale(q))

    def part(self, a, b):
        n = self.n // 2
        return Matrix(n, lambda i, j: self.v[i + n * a][j + n * b])

    def real(self, complex_data):
        # Upper triangle in column order. A Hermitian matrix R+iI is PSD
        # precisely when the real block matrix [R,-I; I,R] is PSD.
        n = self.n
        dim = n * (2 if complex_data else 1)
        values = []
        for j in range(dim):
            for i in range(j + 1):
                e = self.v[i % n][j % n]
                z = self.v[j % n][i % n].bar()
                require(e.re == z.re and e.im == z.im, "internal non-Hermitian pencil")
                require(complex_data or not e.im, "lost imaginary entry")
                values.append(e.re if i // n == j // n else times(-1, e.im))
        return dim, values


def block(rows):
    n = rows[0][0].n
    return Matrix(n * len(rows), lambda i, j: rows[i // n][j // n].v[i % n][j % n])


def triangle(a, b, c, ab, ac, bc):
    return block([[a, ab, ac], [ab.adj(), b, bc], [ac.adj(), bc.adj(), c]])


def tables(obj, who):
    """Extract only the tested channel effects from the response matrices."""
    other = {"alice": "bob", "bob": "alice"}[who]
    exact.keys(obj, [who], [other])
    if other in obj:
        player(obj[other], "11" if other == "alice" else "00", other)
    n, gates = player(obj[who], "11" if who == "alice" else "00", who)

    def pull(x, mask):
        d, cols = gates[x]
        cells = local(cols, mask)

        def entry(r, t):
            return {ij: (Q(a, d), Q(b, d)) for ij, (a, b) in cells[4 * r + t].items()}

        return entry

    endpoint = pull(0 if who == "alice" else 3, 3)
    ep = [endpoint(u, u) for u in range(4)]
    mixed = []
    for mask in (2, 1):
        gate = pull(3 - mask if who == "alice" else mask, mask)
        mixed.append((gate(0, 0), gate(mask, mask), gate(0, mask)))
    return n, ep, mixed


class Model:
    """L_i(x) >= 0, with all linear equalities eliminated before any search."""

    def __init__(self, data, cuts):
        n, ep, mixed = data
        self.n = n
        self.cuts = cuts
        self.complex = any(
            b for row in ep + [m for t in mixed for m in t] for a, b in row.values()
        )
        self.center = [1, 0]
        self.blocks = []
        self.names = []

        def noisy(values, base):
            def at(i, j):
                a, b = values.get((i, j), (0, 0))
                t = base if i == j else 0
                return Entry(combine({0: t} if t else {}, {1: a - t}), {1: b} if b else {})

            return Matrix(n, at)

        e = [noisy(row, Q(1, 4)) for row in ep]
        f = [noisy(row[1], Q(1, 2)) for row in mixed]
        c = [noisy(row[2], 0) for row in mixed]

        # Six independent margins give six pivots. All remaining cells are free.
        r = range(4)
        joint = {(u, b): self.herm(n, Q(1, 16)) for u, b in product(r, r) if b and (u or b == 3)}
        for k, mask in enumerate((2, 1)):
            rest = f[k]
            for (u, b), value in joint.items():
                if b & mask:
                    rest = rest - value
            joint[0, mask] = rest
        for u in r:
            joint[u, 0] = e[u] - joint[u, 1] - joint[u, 2] - joint[u, 3]
        for u, b in product(r, r):
            self.add(f"joint {u:02b},{b:02b}", joint[u, b])
        for k, h in enumerate(cuts):
            require(-1 <= h <= 1, "cosine parameter outside [-1,1]")
            if h == 1:
                continue
            margins = {}
            for s, t in product(range(2), repeat=2):
                entries = [
                    joint[u, b]
                    for u, b in product(r, r)
                    if (b >> (1 - k)) & 1 == s and (u >> k) & 1 == t
                ]
                margins[s, t] = entries[0] + entries[1] + entries[2] + entries[3]
            self.mixed(k, h, margins, c[k])
        self.add("zero lower limit", Matrix(1, lambda i, j: Entry({1: 1})))
        self.add("unit upper limit", Matrix(1, lambda i, j: Entry({0: 1, 1: -1})))

    def add(self, name, m):
        self.names.append(name)
        self.blocks.append(m.real(self.complex and m.n > 1))

    def var(self, center=0):
        j = len(self.center)
        self.center.append(center)
        return {j: 1}

    def full(self):
        return Matrix(self.n, lambda i, j: Entry(self.var(), self.var() if self.complex else {}))

    def herm(self, n, center=0):
        data = {}
        for i in range(n):
            data[i, i] = Entry(self.var(center))
            for j in range(i):
                x = Entry(self.var(), self.var() if self.complex else {})
                data[i, j] = x
                data[j, i] = x.bar()
        return Matrix(n, lambda i, j: data[i, j])

    def skew(self):
        n = self.n
        if self.complex:
            h = self.herm(n)
            return Matrix(n, lambda i, j: h.v[i][j].turn())
        upper = {(i, j): Entry(self.var()) for j in range(n) for i in range(j)}
        return Matrix(
            n, lambda i, j: Entry() if i == j else upper[i, j] if i < j else -upper[j, i]
        )

    def mixed(self, k, h, d, overlap):
        n = self.n
        prefix = f"wire {k + 1}, "
        common = [self.herm(2 * n, Q(1, 8)) for _ in range(2)]
        for t, m in enumerate(common):
            self.add(prefix + f"common {t}", m)
        a0, a1 = [d[0, t] - common[t].part(0, 0) for t in range(2)]
        b0, b1 = [d[1, t] - common[t].part(1, 1) for t in range(2)]
        c = overlap - common[0].part(0, 1) - common[1].part(0, 1)
        if h == -1:
            # The arc consists only of opposite reflections.
            j = self.full()
            self.add(prefix + "opposite 0", block([[a0, j], [j.adj(), b1]]))
            self.add(prefix + "opposite 1", block([[a1, c - j], [(c - j).adj(), b0]]))
            return
        a, b = a0 + a1, b0 + b1
        xv, xz = self.full(), self.full()
        xu = a0 - a1 + self.skew()
        vz = b0 - b1 + self.skew()
        slack = self.herm(n, (1 + h) * Q(1, 8))
        zy = b.scale(h) - slack + self.skew()
        self.add(prefix + "angle slack", slack)
        self.add(prefix + "xuv", triangle(a, a, b, xu, xv, c))
        self.add(prefix + "xvz", triangle(a, b, b, xv, xz, vz))
        self.add(prefix + "xzy", triangle(a, b, b, xz, c, zy))
