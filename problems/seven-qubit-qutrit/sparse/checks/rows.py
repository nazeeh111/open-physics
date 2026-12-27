"""Exact row operations with signed Laurent monomials.

An entry (j, e) maps to a rational coefficient multiplying the free row j
and the monomial with exponent tuple e. H is a list of signed relations.
Rows M annihilate both companion columns. Z expresses all 128 physical
rows in the remaining free rows. The two columns retain rank two.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
from charts import BITS, PAIRS, check, sign

MASKS = (0,) + BITS + PAIRS


def clean(r):
    return {i: a for i, a in r.items() if a}


def primitive(r):
    if not r:
        return {}
    d = lcm(*(c.denominator for c in r.values()))
    w = {i: int(d*c) for i, c in r.items() if c}
    g = gcd(*w.values())
    return {i: c//g for i, c in w.items()} if g > 1 else w


def echelon(rows):
    """Integer row combinations, treating (variable, monomial) as one column."""
    table = {}
    for row in rows:
        r = primitive(row)
        while r:
            i = min(r)
            if i not in table:
                table[i] = primitive(r)
                break
            v = table[i]
            a, b = v[i], r[i]
            if a != 1:
                r = {j: a*c for j, c in r.items()}
            for j, c in v.items():
                value = r.get(j, 0)-b*c
                if value:
                    r[j] = value
                else:
                    r.pop(j, None)
            if r and max(abs(a), abs(b)) > 128:
                r = primitive(r)
    return table


def reduce_rows(rows):
    table = echelon(rows)
    result = {}
    for i in sorted(table, reverse=True):
        row = Counter({i: table[i][i]})
        for k, c in table[i].items():
            if k == i:
                continue
            if k not in result:
                row[k] += c
                continue
            v = result[k]
            for j, d in v.items():
                if j != k:
                    row[j] -= F(c*d, v[k])
        result[i] = primitive(row)
    return list(result.values())


def normal(eqs):
    """Row Hermite operations on x^e = (-1)^q. Last column holds q."""
    if not eqs:
        return ()
    a = [list(row) for row in eqs]
    n = len(a[0])-1
    pivots = []
    for j in range(n):
        k = len(pivots)
        if not any(row[j] for row in a[k:]):
            continue
        while True:
            i = min((i for i in range(k, len(a)) if a[i][j]), key=lambda i: abs(a[i][j]))
            a[i], a[k] = a[k], a[i]
            if a[k][j] < 0:
                a[k] = [-t for t in a[k]]
            a[k][-1] %= 2
            for i in range(len(a)):
                if i != k:
                    q = a[i][j]//a[k][j]
                    if q:
                        a[i] = [t-q*u for t, u in zip(a[i], a[k])]
                    a[i][-1] %= 2
            if all(not row[j] for row in a[k+1:]):
                break
        pivots.append(j)
    if any(r[-1] % 2 for r in a[len(pivots):]):
        return None
    return tuple((j, tuple(r)) for j, r in zip(pivots, a))


def extend(H, eqs):
    if H is None:
        return None
    return normal([q for _, q in H]+list(eqs)) if eqs else H


def residue(H, w):
    for i, v in H:
        if w[i]:
            a = w[i]//v[i]
            if a:
                w = tuple(x-a*y for x, y in zip(w, v))
    return w[:-1] + (w[-1] % 2,)


def implies(H, K):
    return all(not any(residue(H, q)) for _, q in K)


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b))


def pivotable(row):
    return 1 in Counter(i for i, u in row).values()


class System:
    def __init__(self, S, chart, H=()):
        self.S = S
        self.p, self.m, X = chart
        self.X = {s: (tuple(x[1:]), x[0]) for s, x in zip(S, X)}  # conjugated word
        self.H = H
        self.zero = (0,)*(self.p+self.m)
        for _, q in H:
            if any(q[self.p:-1]):
                check(not any(q[:self.p]) and not q[-1], 'positive relations')

    def conjugate(self, u):
        return tuple(-a for a in u[:self.p]) + u[self.p:]

    def char(self, w):
        if not self.H:
            return w, 1
        u = residue(self.H, w+(0,))
        return u[:-1], 1-2*u[-1]

    def add(self, u, v):
        return self.char(tuple(x+y for x, y in zip(u, v)))

    def collect(self, row):
        if not self.H:
            return row
        r = Counter()
        for (i, u), c in row.items():
            v, b = self.char(u)
            r[i, v] += b*c
        return clean(r)

    def cross(self):
        """Matrix units, with projectors onto 1 on any remaining marked sites."""
        rows = []
        for f in MASKS:
            for mask in MASKS:
                if f & ~mask:
                    continue
                for b in MASKS:
                    if b & ~f:
                        continue
                    a = (mask ^ f) | b
                    rows.append({(s ^ f, u): c for s, (u, c) in self.X.items()
                                 if s & mask == a})
        check(len(rows) == 211, 'cross equations')
        rows.append({(127 ^ s, self.conjugate(u)): c*sign(s)
                     for s, (u, c) in self.X.items()})
        return rows

    def substitute(self, row, i, val):
        on = [(u, q) for (t, u), q in row.items() if t == i]
        if not on:
            return row
        r = {k: q for k, q in row.items() if k[0] != i}
        for u, c in on:
            for (t, v), d in val.items():
                w, b = self.add(u, v)
                a = r.get((t, w), 0)+c*d*b
                if a:
                    r[t, w] = a
                else:
                    r.pop((t, w), None)
        return r

    def eliminate(self, M, cap):
        order = []
        rows = [a.copy() for a in M if a]
        while rows:
            cnt = Counter(i for row in rows for i, u in row)
            def choices():
                for j, row in enumerate(rows):
                    counts = Counter(i for i, u in row)
                    for (i, u), q in row.items():
                        if counts[i] == 1:
                            cost = cnt[i] if len(row) > 2 else -cnt[i]
                            yield (len(row), cost, abs(q) != 1, i, j, u, q)
            pivot = min(choices(), default=None)
            if pivot is None:
                break
            _, _, _, i, j, u, q = pivot
            row = rows.pop(j)
            del row[i, u]
            val = {}
            c = F(-1, q) if abs(q) != 1 else -q
            for (k, v), d in row.items():
                check(k != i, 'monomial pivot')
                w, b = self.char(minus(v, u))
                check((k, w) not in val, 'character cancellation')
                val[k, w] = d*b*c
            order.append((i, val))
            rows = [x for r in rows if (x := self.substitute(r, i, val))]
            if max(map(len, rows), default=0) > cap:
                break
        return order, rows

    def back(self, order):
        y = {}
        for i, row in reversed(order):
            for t in sorted({t for t, u in row} & y.keys()):
                row = self.substitute(row, t, y[t])
            y[i] = row
        return [y.get(i, {(i, self.zero): 1}) for i in range(128)]

    def apply(self, order, Z, D):
        for i, val in order:
            check(i in D, 'free index')
            Z = [self.substitute(row, i, val) for row in Z]
        return Z, D-{i for i, _ in order}

    def root(self):
        """Initial elimination. The term budgets only control when to change pivots."""
        check(not self.H, 'root relations')
        order, M = self.eliminate(self.cross(), 400)
        Z = self.back(order)
        D = set(range(128))-{i for i, _ in order}
        while M and len(D) >= 2:
            T = reduce_rows(M)
            if not any(map(pivotable, M+T)):
                M = T
                break
            order, N = self.eliminate(sorted(T+M, key=len), 260)
            if not order:
                break
            M = N
            Z, D = self.apply(order, Z, D)
            if len(M) > 810 or max(map(len, M), default=0) > 260:
                M = reduce_rows(M)
                if max(map(len, M), default=0) > 260:
                    break
        return M, Z, D

    def refine(self, M, Z, D):
        M = [self.collect(row) for row in M if row]
        Z = [self.collect(row) for row in Z]
        while True:
            M = [m for m in M if m]
            if len(D) < 2 or not M:
                break
            if not any(map(pivotable, M)):
                M = reduce_rows(M)
                if not any(map(pivotable, M)):
                    break
            order, N = self.eliminate(M, 580)
            if not order:
                break
            M = N
            Z, D = self.apply(order, Z, D)
        return M, Z, D
