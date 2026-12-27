"""Independent interpreter for guide.json. It treats the guide as untrusted.

The guide chooses pivots and suggests case splits. It supplies neither the
equations nor the outcome of the test. Every elementary operation is replayed.
"""
from fractions import Fraction
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd
from functools import lru_cache

from tori import hermite, require

bits = [1 << j for j in range(7)]
tests = [0]+bits+[i | j for i, j in combinations(bits, 2)]


def neg(x):
    return tuple(-i for i in x)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def tidy(R):
    return {k: c for k, c in R.items() if c}


def parity(x):
    return -1 if x.bit_count() % 2 else 1


def lattice(L):
    if not L:
        return ()
    n = len(L[0])-1
    require(all(len(x) == n+1 and all(type(a) is int for a in x) for x in L),
            'integer relations')
    u, v = hermite([t[:-1][::-1]+(t[-1],) for t in L], n)
    if any(x[-1] % 2 for x in v):
        return None
    return tuple(t[:-1][::-1]+(t[-1] % 2,) for t in u)


@lru_cache(maxsize=32768)
def normal(L, x):
    a = list(x)
    for row in L:
        j = next(i for i, v in enumerate(row) if v)
        q = a[j]//row[j]
        if q:
            for k in range(j, len(row)):
                a[k] -= q*row[k]
    a[-1] %= 2
    return tuple(a)


def inside(L, subsets):
    return L is None or any(all(not any(normal(L, q)) for q in K) for K in subsets)


def rowbasis(rows):
    """Reduced row space over Q. No elimination modulo a prime is used."""
    T = {}
    for row in rows:
        w = row.copy()
        while w:
            j = min(w)
            a = w[j]
            if j not in T:
                T[j] = {k: Fraction(v, a) for k, v in w.items()}
                break
            for k, c in T[j].items():
                w[k] = w.get(k, 0)-a*c
                if not w[k]:
                    del w[k]
    for j in sorted(T, reverse=True):
        for k in sorted(T[j].keys() & T.keys() - {j}):
            a = T[j].get(k, 0)
            if a:
                for l, c in T[k].items():
                    T[j][l] = T[j].get(l, 0)-a*c
        T[j] = tidy(T[j])
    return [T[j] for j in sorted(T, reverse=True)]


def pauli(X):
    # Average the signed shifts over the phase masks of the chosen support.
    # Their common support has size at most two, including when a phase
    # mask and a flip overlap. The irrelevant Pauli phase is removed.
    rows = []
    for f in tests:
        for t in tests:
            if f & ~t:
                continue
            Z = [z for z in tests if z & ~t == 0]
            require(len(Z) == 1 << t.bit_count(), 'phase masks')
            for i in tests:
                if i & ~f:
                    continue
                e = ((t ^ f) | i)
                row = {}
                for s, (u, d) in X.items():
                    z = sum(parity((s ^ e) & b) for b in Z)
                    require(z in (0, len(Z)), 'character sum')
                    if z:
                        row[s ^ f, u] = d
                rows.append(row)
    require(len(rows) == 211, 'all shifts')
    return list(filter(bool, rows))


class Ring:
    def __init__(self, chart, L):
        self.p, m, self.X = chart
        self.zero = (0,)*(self.p+m)
        self.L = L
        for a in L:
            require(len(a) == len(self.zero)+1, 'character length')
            if any(a[self.p:-1]):
                require(not any(a[:self.p]) and not a[-1], 'positive powers')

    def conjugate(self, w):
        return neg(w[:self.p])+w[self.p:]

    def image(self, u):
        v = normal(self.L, u+(0,))
        return v[:-1], 1-2*v[-1]

    def collect(self, a):
        b = Counter()
        for (i, v), d in a.items():
            w, s = self.image(v)
            b[i, w] += d*s
        return tidy(b)

    def initial(self):
        M = pauli(self.X)
        M.append({(s ^ 127, self.conjugate(w)): b*parity(127 ^ s)
                  for s, (w, b) in self.X.items()})
        return M, [{(i, self.zero): 1} for i in range(128)], set(range(128))

    def pivots(self, M, Z, D, steps):
        M = list(filter(bool, M))
        # Eliminate immediately from the physical reconstruction at each step.
        for i, j in steps:
            require(i in D and 0 <= j < len(M), 'pivot location')
            r = M.pop(j)
            (u, c), = [(a, d) for (h, a), d in r.items() if h == i]
            require(c, 'nonzero pivot')
            quotient = [((h, plus(w, neg(u))), Fraction(-d, c))
                        for (h, w), d in r.items() if h != i]
            def replace(b):
                if not any(t == i for t, a in b):
                    return b
                out = Counter()
                for (t, w), d in b.items():
                    if i != t:
                        out[t, w] += d
                    else:
                        for (h, v), x in quotient:
                            a, s = self.image(plus(w, v))
                            out[h, a] += d*s*x
                return tidy(out)
            M = list(filter(bool, map(replace, M)))
            Z = list(map(replace, Z))
            D = D-{i}
        return M, Z, D

    def quotient(self, r, q):
        """Verify a factorization by multiplying back every coefficient."""
        b = 1-2*q[-1]
        z = q[:-1]
        require(not any(z[self.p:]) and any(z), 'phase binomial')
        rem = Counter(r)
        P = {}
        for (i, a) in sorted(r):
            if rem[i, a]:
                v, s = self.image(plus(a, z))
                require(v > a, 'increasing coefficient')
                P[i, a] = rem[i, a]
                rem[i, v] += s*b*rem[i, a]
                del rem[i, a]
        require(not tidy(rem), 'polynomial division')
        U = Counter(P)
        for (i, a), d in P.items():
            v, s = self.image(plus(a, z))
            U[i, v] -= d*b*s
        require(tidy(U) == r, 'binomial multiplication')
        return P

    def determinant(self, a, b):
        out = Counter()
        for (i, u), c in a.items():
            for (j, v), d in b.items():
                if i != j:
                    w, s = self.image(plus(u, v))
                    out[w] += c*d*s*(1 if i < j else -1)
        return tidy(out)

    def alternatives(self, P):
        """Cover cancellations among nonzero terms, using only necessary conditions."""
        e = list(P)
        def relation(x, y):
            z = plus(x, neg(y))
            q = int(P[x]*P[y] > 0)
            h, r = z[:self.p], z[self.p:]
            paths = [h+(0,)*len(r)+(q,)]
            if abs(P[x]) == abs(P[y]) and any(r):
                paths.append((0,)*self.p+tuple(t//gcd(*r) for t in r)+(0,))
            return tuple(paths)
        if not e:
            return [()]
        if len(e) == 1:
            return []
        if len({x[:self.p] for x in e}) == 1 and all(P[x]*P[e[0]] > 0 for x in e):
            return []
        if len(e) == 2:
            u, v = e
            if u[self.p:] == v[self.p:] and abs(P[u]) != abs(P[v]):
                return []
            return [relation(u, v)]
        if len({x[self.p:] for x in e}) != 1:
            return [()]
        i = max(e, key=lambda v: abs(P[v]))
        d = 2*abs(P[i])-sum(abs(y) for y in P.values())
        if d > 0:
            return []
        if d == 0:
            return [sum((relation(i, j) for j in e if i != j), ())]
        if len(e) == 4 and len(set(map(abs, P.values()))) == 1:
            a, b, c, d = e
            return [relation(a, v)+relation(w, z) for v, w, z in
                    ((b, c, d), (c, b, d), (d, b, c))]
        return [()]

    def force(self, i, M, covered):
        """If row i is nonzero, its scalar annihilators vanish. Check that
        their simultaneous vanishing is covered by proved subproblems."""
        by = defaultdict(list)
        tests = []
        for row in M:
            ids = {k for k, _ in row}
            if ids == {i}:
                tests.append({m: a for (_, m), a in row.items()})
            if len(ids) == 2 and i in ids and len(row) <= 14:
                by[tuple(sorted(ids))].append(row)
        for R in by.values():
            for p, q in combinations(R[:22], 2):
                a = self.determinant(p, q)
                if a and len(a) <= 18:
                    tests.append(a)
        active = {self.L}
        for P in sorted(tests, key=len):
            W = self.alternatives(P)
            if W == [()]:
                continue
            keep = set()
            for L in active:
                for h in W:
                    s = lattice(L+h)
                    if not inside(s, covered):
                        keep.add(s)
            active = keep
            if not active:
                return
        require(not active, ('variable case', i, self.L, active))

    def test_rows(self, A, D):
        # Choose a nonzero vector of the plane annihilating one free row.
        for i in D:
            S = [j for j, z in enumerate(A) if any(h != i for h, _ in z)]
            if len(S) < 16:
                return True
            for a, b in combinations(bits, 2):
                c = Counter(x & (a | b) for x in S)
                if len(c) < 4 or min(c.values()) < 3:
                    return True
        return False

    def parity(self, Z):
        for a, b, c in combinations(bits, 3):
            h = a | b | c
            if all(parity(v & h) == 1 for v in self.X) and all(
                    not t or parity(i & h) < 0 for i, t in enumerate(Z)):
                return True
        return False

    def five_term(self):
        # The second magnitude is strictly larger than each of 1 and
        # the first magnitude. Test all the two-bit transition sums.
        for v in self.L:
            i, j = v[-3:-1]
            if j and i*j <= 0 and abs(i) <= abs(j):
                return True
        fixed = not any(normal(self.L, (0,)*8+(1, 0, 0)))
        for a, b in combinations(bits, 2):
            for d in (0, b):
                P = Counter()
                for i, (u, c) in self.X.items():
                    j = i ^ a ^ b
                    if j not in self.X or i & (a | b) != d:
                        continue
                    v, e = self.X[j]
                    t, s = self.image(plus(u, self.conjugate(v)))
                    r = t
                    if fixed and t[-2] == 0 and t[-1] % 2 == 0:
                        r = t[:-2]+(0, 0)
                        s *= Fraction(2)**(t[-1]//2)
                    P[r] += c*e*s
                if not any(lattice(self.L+L) is not None
                           for L in self.alternatives(tidy(P))):
                    return True
        return False
