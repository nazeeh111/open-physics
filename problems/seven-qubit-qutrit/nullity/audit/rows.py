"""Read back the compiled generator and rebuild its rows in physical coordinates."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "checks"))
import pauli as p
from pauli import check
import integer

Q = range(4)
pairs = list(product(Q, repeat=2))


def sign(z, k):
    return 1 - 2 * ((z & k).bit_count() % 2)


def errors(key):
    g, a, b = key
    basis = (0, a, b, a ^ b)
    col = [0] * 7
    for bit, (j, i) in enumerate((j, i) for j in range(7) for i in range(j)):
        if (g >> bit) & 1:
            col[i] ^= 1 << j
            col[j] ^= 1 << i
    out = []
    for size in (1, 2):
        for sites in combinations(range(7), size):
            for labels in product((1, 2, 3), repeat=size):
                x = 0
                d = 0
                for j, c in zip(sites, labels):
                    if c & 1:
                        x |= 1 << j
                        d ^= col[j]
                    if c & 2:
                        d ^= 1 << j
                out.append((size, d, x))
    check(len(set(out)) == 210, "distinct physical errors")
    central = defaultdict(list)
    other = []
    for _, d, x in sorted(out):
        h = min(d ^ w for w in basis)
        k = basis.index(d ^ h) + 2 * (1 - sign(a, x)) + 4 * (1 - sign(b, x))
        if h:
            other.append((h, x, k))
        else:
            central[k].append(x)
    return central, other


def strip(row):
    return tuple(sorted((j, v) for j, v in row.items() if v))


def canonical(row):
    t = strip(row)
    if not t:
        return ()
    d = gcd(*(x for j, x in t))
    if t[0][1] < 0:
        d = -d
    return tuple((j, x // d) for j, x in t)


class Table:
    def __init__(self, m):
        self.m = m
        self.central, self.other = errors(m.key)
        check(
            set(m.R) == set(self.central)
            and all([x for x, z in m.R[k]] == self.central[k] for k in m.R),
            "physical representatives",
        )
        self.V = {}
        self.ends = defaultdict(set)
        self.groups = defaultdict(list)
        self.slots = {}
        size = 0
        for h in sorted(m.groups):
            start = 0
            for f, g in sorted(m.groups[h]):
                check(f <= g and f ^ g == h, "pair label")
                self.groups[h].append((f, g))
                self.ends[f].add(g)
                self.ends[g].add(f)
                W = m.basis[f, g]
                for a, b in pairs:
                    v = [(start + i, c) for i, c in enumerate(W[4 * a + b]) if c]
                    self.V[f, g, a, b] = v
                    if g != f:
                        self.V[g, f, b, a] = [(j, -v) for j, v in v]
                start += len(W[0])
            check(m.d[h] == start and m.offset[h] == size, "block size")
            for j in range(start):
                for i in range(j + 1):
                    self.slots[h, i, j] = self.slots[h, j, i] = size
                    size += 1
        check(self.V == m.ids and size == m.n, "basis coordinates")

    def entry(self, row, f, g, i, j, r, s, k, l, w):
        h = f ^ g
        for a, u in self.V[f, g, i, j]:
            for b, v in self.V[r, s, k, l]:
                row[self.slots[h, a, b]] += w * u * v

    def off(self, f, h, x, k):
        r = f ^ h
        edges = [(g, sign(x, g)) for g in self.ends[f] if g ^ h in self.ends[r]]
        if not edges:
            return
        for w, d in pairs:
            row = Counter()
            for g, c in edges:
                for i in Q:
                    self.entry(row, f, g, i, w, r, g ^ h, i ^ d, w ^ (k % 4), c * sign(k // 4, i))
            yield row

    def left(self, f, x, k, l):
        """Mean l times the spectator trace for a representative of k."""
        row = Counter()
        a = (k ^ l) % 4
        for g in self.ends[f]:
            c = sign(x, g)
            for i, j in pairs:
                v = c * sign(k // 4, j) * sign((k ^ l) // 4, i) * sign(l // 4, i ^ j ^ (l % 4))
                self.entry(row, f, g, i, j, f, g, i ^ a, j ^ (k % 4), v)
        return row

    def equations(self):
        m = self.m
        for h, x, k in self.other:
            for f in self.ends:
                if f < f ^ h and f ^ h in self.ends:
                    yield from self.off(f, h, x, k)
        for k, X in self.central.items():
            for f in self.ends:
                for x in X:
                    if k in m.Z:
                        yield from self.off(f, 0, x, k)
                    v = self.left(f, x, k, 0)
                    v.subtract(self.left(f, 0, 0, k))
                    yield v
            if k in m.Z:
                continue
            for l in range(1, 16):
                if l in m.Z:
                    continue
                separable = False
                if m.t >= 0:
                    U, V = p.axes(m.t)
                    separable = (k in U and l in V) or (l in U and k in V)
                if not separable and len(X) == 1:
                    continue
                for f in self.ends:
                    if separable:
                        b = self.left(f, 0, 0, k ^ l)
                        ref = {j: c * sign(k // 4, l % 4) for j, c in b.items()}
                        use = X
                    else:
                        ref = self.left(f, X[0], k, l)
                        use = X[1:]
                    for x in use:
                        v = self.left(f, x, k, l)
                        v.subtract(ref)
                        yield v
        for k in m.Z:
            for group in self.groups.values():
                for n, (f, g) in enumerate(group):
                    for r, s in group[n:]:
                        for i, j, u in product(Q, repeat=3):
                            v = i ^ j ^ u ^ (k % 4)
                            row = Counter()
                            for a in Q:
                                self.entry(
                                    row,
                                    f,
                                    g,
                                    i ^ a,
                                    j ^ a,
                                    r,
                                    s,
                                    u ^ a,
                                    v ^ a,
                                    sign(k // 4, i ^ j ^ a),
                                )
                            yield row

    def tests(self, Qset):
        m = self.m
        for tag, row in Qset.items():
            kind, f, g, *more = tag
            other = Counter()
            if kind in ("pair", "trace"):
                use = [(f, g)] if kind == "pair" else self.ends_list()
                for r, s in use:
                    for i, j in pairs:
                        self.entry(other, r, s, i, j, r, s, i, j, 1)
            if kind in ("total", "mean", "allmean"):
                for r in m.D if kind == "allmean" else [f]:
                    for k in set(self.central) - m.Z if kind == "total" else [g]:
                        for s in self.ends[r]:
                            x = self.central[k][0]
                            for i, j in pairs:
                                self.entry(
                                    other,
                                    r,
                                    s,
                                    i,
                                    j,
                                    r,
                                    s,
                                    i,
                                    j ^ (k % 4),
                                    sign(x, s) * sign(k // 4, i),
                                )
            if kind in ("q", "r"):
                r, k = more
                s = r ^ f ^ g
                for i, j in pairs:
                    b = (k % 4) ^ (i ^ j if kind == "r" else 0)
                    self.entry(other, r, s, i, b, r, s, j, b, sign(k // 4, i) * sign(k // 4, j))
            check(strip(row) == strip(other), ("test row", tag))

    def ends_list(self):
        return [(u, v) for u, A in self.ends.items() for v in A]


def verify(m, dynamic):
    if not m.n:
        return (0, 0)
    n, packed = integer.cpp(m)
    expected = set()
    it = iter(packed)
    for _ in range(n):
        length = next(it)
        T = tuple((next(it), next(it)) for j in range(length))
        check(T and T not in expected, "canonical output")
        expected.add(T)
    check(next(it, None) is None, "compiled row count")
    table = Table(m)
    actual = {canonical(v) for v in table.equations()}
    actual.discard(())
    check(
        expected == actual,
        ("linear equations", m.key, m.t, len(expected - actual), len(actual - expected)),
    )
    targets = integer.checkvec(m)[0] if dynamic else integer.observe(m)
    table.tests(targets)
    return (n, len(targets))
