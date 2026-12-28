"""Coordinates of a two-column companion and the possible products of its minors."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from branches import linked
from sieve import width, BOTH, context
from pauli import check
from cells import sign


def mu(a, b):
    """M_a M_b = mu(a,b) M_(a xor b)."""
    return sign((a >> 2) & b)


def tau(a):
    return mu(a, a)


class Frame:
    def __init__(self, case, columns, imaginary):
        self.y = case
        self.coords = [(f, u) for f, V in sorted(columns.items()) for u in V]
        check(
            set(case.dim) == set(columns)
            and all(len(columns[f]) == d for f, d in case.dim.items()),
            "basis length",
        )
        self.pairs, self.ids, self.virt = [], {}, []
        blocks = defaultdict(list)
        for a, b in combinations(range(len(self.coords)), 2):
            f, u = self.coords[a]
            g, v = self.coords[b]
            if f not in case.adjacent[g]:
                continue
            j = len(self.pairs)
            blocks[f ^ g].append(j)
            self.pairs.append((a, b))
            self.ids[a, b] = j, 1
            self.ids[b, a] = j, -1
            self.virt.append(u ^ v)
        self.labels, self.num, self.diag, self.bits = [], {}, set(), []
        for L in blocks.values():
            for i, j in combinations_with_replacement(L, 2):
                for b in range(1 + int(imaginary and i != j)):
                    k = len(self.labels)
                    if i == j:
                        self.diag.add(k)
                    self.num[i, j, b] = k, 1
                    self.num[j, i, b] = k, (-1) ** b
                    self.labels.append((i, j))
                    self.bits.append(b)
        self.cells = defaultdict(list)
        self.anchors = defaultdict(list)
        for i, (f, a) in enumerate(self.coords):
            for j, (g, b) in enumerate(self.coords):
                self.cells[f ^ g].append((i, j, f, a, b))
                if i <= j:
                    self.anchors[f ^ g].append((i, j))

    def factors(self, a, b, i, j):
        """conj(minor[a,j]) * minor[b,i], with ordering and imaginary signs."""
        if (a, j) in self.ids and (b, i) in self.ids:
            l, s = self.ids[a, j]
            r, t = self.ids[b, i]
            for w in (0, 1):
                if (l, r, w) in self.num:
                    k, h = self.num[l, r, w]
                    yield k, h * s * t, w

    def closure(self, live):
        """Remove coordinates which cannot have a sufficiently large joint support."""
        H = context(self.y.key)[2]

        def ok(U):
            return width({self.coords[i][0] for i in U}, H) in BOTH

        while live:
            A = [set() for _ in self.coords]
            for j in live:
                a, b = self.pairs[j]
                A[a].add(b)
                A[b].add(a)
            allowed = {j: A[a] | A[b] for j, (a, b) in enumerate(self.pairs) if j in live}
            stay = {j for j, T in allowed.items() if ok(T)}
            if stay != live:
                live = stay
                continue
            V = {self.pairs[j] for j in live}
            cols = set()
            for k, (i, j) in enumerate(self.labels):
                if i not in live or j not in live:
                    continue
                if linked(self.pairs[i], self.pairs[j], V) and ok(allowed[i] & allowed[j]):
                    cols.add(k)
            check(all(self.num[i, i, 0][0] in cols for i in live), "diagonals")
            return live, cols
        return set(), set()
