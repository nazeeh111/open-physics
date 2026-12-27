"""Cover the possible kernels of the linear conditions.

All cuts have one of two justifications. A signed monomial is either the
specified sign or it is different from that sign. A scalar annihilating
a nonzero free row must vanish. Tests may be omitted to limit expansion.
"""
from collections import Counter, defaultdict
from itertools import chain, combinations
from math import gcd

from charts import PAIRS, check, sign
from rows import System, clean, extend, implies, minus


def consistent(H, avoid):
    return H is not None and not any(implies(H, K) for K in avoid)


def square_split(A):
    for _, q in A.H:
        if q[-1] or any(x % 2 for x in q[:-1]):
            continue
        a = tuple(x//2 for x in q[:-1])
        # A positive real ratio has a unique positive square root.
        values = [0] if any(a[A.p:]) else [0, 1]
        return [extend(A.H, (a+(s,),)) for s in values]
    return []


def label(q, r, s, p, m):
    d = minus(q, r)
    t = [d[:p]+(0,)*m+(s,)]
    if any(d[p:]):
        # For positive arguments divide the relation by its content.
        g = gcd(*d[p:])
        t.append((0,)*p+tuple(v//g for v in d[p:])+(0,))
    return tuple(t)


def cancel(A, poly):
    """Necessary alternatives for a scalar Laurent polynomial to vanish."""
    c = {u: x for (_, u), x in poly.items()}
    check(len({j for j, _ in poly}) <= 1, 'scalar row')
    if not c:
        return [()]
    if len(c) == 1:
        return []
    p, m = A.p, A.m
    def compare(u, v):
        return label(u, v, int(c[u]*c[v] > 0), p, m)
    if len(c) == 2:
        a, b = c
        if abs(c[a]) == abs(c[b]):
            return [compare(a, b)]
        if a[p:] == b[p:]:
            return []
        return [compare(a, b)[:1]]
    if m and len({a[p:] for a in c}) != 1:
        return [()]
    u = max(c, key=lambda i: abs(c[i]))
    b = sum(map(abs, c.values()))-abs(c[u])
    if b < abs(c[u]):
        return []
    if b == abs(c[u]):
        return [tuple(chain.from_iterable(compare(u, w) for w in c if w != u))]
    if len(c) == 4 and len({abs(t) for t in c.values()}) == 1:
        out = []
        for w in c:
            if w != u:
                x, y = sorted(set(c)-{u, w})
                out.append(compare(u, w)+compare(x, y))
        return out
    return [()]


def alternatives(A, polys):
    for poly in polys:
        if len({u[:A.p] for _, u in poly}) == 1 and (
                min(poly.values()) > 0 or max(poly.values()) < 0):
            return []
    possible = [A.H]
    for P in sorted(polys, key=len):
        branches = cancel(A, P)
        if branches == [()]:
            continue
        new = {extend(H, q) for H in possible for q in branches}
        possible = []
        for h in sorted(new-{None}, key=lambda H: (len(H), H)):
            if not any(implies(h, k) for k in possible):
                possible.append(h)
        if not possible or len(possible) > 18:
            break
    return possible


def demands(A, M, D):
    """For each row i, list necessary alternatives when this row is nonzero."""
    polys, pairs = defaultdict(list), defaultdict(list)
    for row in M:
        supp = tuple(sorted({i for i, _ in row}))
        if len(supp) == 1:
            polys[supp[0]].append(row)
        if len(supp) == 2 and len(row) <= 14:
            pairs[supp].append(row)
    for (i, j), rows in pairs.items():
        for P, Q in combinations(rows[:22], 2):
            det = Counter()
            for (s, u), c in P.items():
                for (t, v), d in Q.items():
                    if s == t:
                        continue
                    w, b = A.add(u, v)
                    det[i, w] += c*d*b*(1 if s < t else -1)
            a = clean(det)
            if 0 < len(a) <= 18:
                polys[i].append(a)
                polys[j].append(a)
    return {i: alternatives(A, polys[i]) for i in sorted(D)}


def factors(A, row):
    """Find factorizations row = (1 + s x^e) P. Check the entire product."""
    if len(row) < 2 or len(row) > 32 or any(q[i] > 1 for i, q in A.H):
        return
    by = defaultdict(list)
    for i, u in row:
        by[i].append(u)
    x = min(by.values(), key=len)
    v = min(x)
    for w in sorted(x):
        h = minus(w, v)
        if w == v or any(h[A.p:]):
            continue
        for s in (1, -1):
            rem = row.copy()
            P = {}
            for j, u in sorted(row):
                c = rem[j, u]
                if not c:
                    continue
                z, k = A.add(u, h)
                if (j, z) not in rem or z <= u:
                    break
                rem[j, z] -= c*k*s
                P[j, u] = c
            else:
                prod = Counter(P)
                for (j, u), c in P.items():
                    z, k = A.add(u, h)
                    prod[j, z] += c*s*k
                check(clean(prod) == row and len(P) < len(row), 'common factor')
                yield h+(int(s == 1),), P


def rowtest(S, Z, D):
    if len(D) < 2:
        return 'dimension'
    T = [i for i, row in enumerate(Z) if row]
    for h in range(128):
        if h.bit_count() == 3 and all(sign(h & i) == 1 for i in S):
            if all(sign(h & i) == -1 for i in T):
                return 'parity'
    if len(T) < 17:
        return 'support'
    forced = Counter(next(iter(row))[0] for row in Z if len(row) == 1)
    if len(T)-max(forced.values(), default=0) < 16:
        return 'support'
    for h in PAIRS:
        counts = Counter(i & h for i in T)
        if len(counts) < 4 or min(counts.values()) < 3:
            return 'cell'
        blocks = Counter()
        for i in T:
            J = {a for a, _ in Z[i]}
            if len(J) == 1:
                blocks[i & h, next(iter(J))] += 1
        if any(counts[v]-n < 3 for (v, j), n in blocks.items()):
            return 'cell'
    return None


def self_test(A):
    """Only used on support 7. Here the last two variables are positive u,v
    with v^2 = 1+u^2."""
    for _, q in A.H:
        i, j = q[-3:-1]
        if j < 0:
            i, j = -i, -j
        if j > 0 and i <= 0 and j+i >= 0:
            return True
    for h in PAIRS:
        for b in (0, h & -h):
            poly = Counter()
            for i, (u, c) in A.X.items():
                if i & h != b or i ^ h not in A.X:
                    continue
                v, d = A.X[i ^ h]
                w, s = A.add(u, A.conjugate(v))
                poly[0, w] += s*c*d
            P = clean(poly)
            if P and not alternatives(A, [P]):
                return True
    return False


def omit(rows, removed):
    return [{(i, u): c for (i, u), c in row.items() if i not in removed}
            for row in rows]


class Proof:
    def __init__(self, j, k, S, chart, terminal):
        self.j, self.k = j, k
        self.S, self.chart = S, chart
        self.terminal = terminal
        self.count = Counter()

    def run(self):
        A = System(self.S, self.chart)
        self.visit((), *A.root(), ())
        return self.count

    def visit(self, H, M, Z, D, avoid):
        if not consistent(H, avoid):
            self.count['covered'] += 1
            return
        self.count['nodes'] += 1
        A = System(self.S, self.chart, H)
        if self.j == 7 and self_test(A):
            self.count['self'] += 1
            return
        branches = square_split(A)
        if branches:
            for h in branches:
                check(h != H, 'square split')
                self.visit(h, M, Z, D, avoid)
            return
        seen = set()
        while True:
            M, Z, D = A.refine(M, Z, D)
            why = rowtest(self.S, Z, D)
            if why:
                self.count[why] += 1
                return
            if not M:
                break
            choices = {i: [q for q in L if consistent(q, avoid)]
                       for i, L in demands(A, M, D).items()}
            removed = {i for i, L in choices.items() if not L}
            if removed:
                self.count['zero'] += 1
                M, Z, D = omit(M, removed), omit(Z, removed), D-removed
                continue
            ranks = [(len(T), -min(len(h) for h in T), i)
                     for i, T in choices.items() if T != [H]]
            if ranks:
                _, _, i = min(ranks)
                self.count['case'] += 1
                for h in choices[i]:
                    self.visit(h, M, Z, D, avoid)
                    avoid += (h,)
                M, Z, D = omit(M, {i}), omit(Z, {i}), D-{i}
                continue
            candidates = [(q, P) for row in M for q, P in factors(A, row)
                          if (q, tuple(sorted(P.items()))) not in seen]
            if not candidates:
                break
            q = Counter(v for v, _ in candidates).most_common(1)[0][0]
            self.count['factor'] += 1
            h = extend(H, (q,))
            self.visit(h, M, Z, D, avoid)
            if h is not None:
                avoid += (h,)
            seen.update((v, tuple(sorted(P.items()))) for v, P in candidates if v == q)
            M = M+[P for v, P in candidates if v == q]
        self.terminal(self.j, self.k, self.count['last'], A, M, Z, D, avoid)
        self.count['last'] += 1
