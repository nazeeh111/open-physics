"""Linear spaces containing all possible marked minor vectors. Exact rational spans."""

from collections import Counter, defaultdict
from itertools import combinations, product
from functools import lru_cache
from math import gcd
import itertools
import pauli as p
import sieve
from pauli import check
from sieve import context
from branches import lines

J = range(4)
indices = list(product(J, J))


def sign(t):
    return 1 - 2 * p.parity(t)


def transpose(M):
    return [list(t) for t in zip(*M)]


def mm(A, B):
    C = transpose(B)
    return [[sum(i * j for i, j in zip(x, y)) for y in C] for x in A]


def width(A):
    return len(A[0]) if A else 0


def restrict(W, rows):
    if not rows or not width(W):
        return W
    M = mm(rows, W)
    if not any(any(v) for v in M):
        return W
    K = rnull(M, width(W))
    if not width(K):
        return [[] for v in W]
    # Recompute a sparse basis of the retained range.
    return rnull(transpose(rnull(transpose(mm(W, K)))))


def complete(B, t, u):
    F = set(B)
    if u != None:
        F.update(j ^ u for j in range(16) if p.trans(j) or j == t)
    if t >= 0:
        for T in p.axes(t):
            for a, b in combinations(B, 2):
                if a ^ b in T:
                    F.update(a ^ j for j in T)
    return tuple(sorted(F))


def rnull(R, n=16):
    # Column basis of rational kernel with small integral entries.
    piv = {}
    for v in R:
        a = list(map(int, v))
        while any(a):
            z = next(i for i, x in enumerate(a) if x)
            if z not in piv:
                m = gcd(*a) * (1 if a[z] > 0 else -1)
                piv[z] = [x // m for x in a]
                break
            row = piv[z]
            a = [u * row[z] - w * a[z] for u, w in zip(a, row)]
    out = []
    for j in range(n):
        if j in piv:
            continue
        v = [0] * n
        v[j] = 1
        for i in sorted(piv, reverse=True):
            a = piv[i]
            m = gcd(sum(x * y for x, y in zip(a, v)), a[i])
            v = [x * (a[i] // m) for x in v]
            v[i] = -sum(x * y for x, y in zip(a, v)) // a[i]
        check(all(not sum(x * y for x, y in zip(a, v)) for a in R), "rational kernel")
        out.append(v)
    return transpose(out) if out else [[] for _ in range(n)]


@lru_cache(4096)
def block(B, C, eq):
    R = []
    for axis, seq in enumerate((B, C)):
        for k in seq:
            x, z = k & 3, k >> 2
            w = [0] * 16
            for u in J:
                w[4 * u + x if axis == 0 else 4 * x + u] = sign(z & u)
            R.append(w)
    if eq:
        for i in J:
            for j in range(i + 1):
                v = [0] * 16
                v[4 * i + j] += 1
                v[4 * j + i] += 1
                R.append(v)
    return rnull(R)


# Packed monomials of degree at most seven; no exponent can exceed seven.
x = tuple(1 << (3 * j) for j in J)


@lru_cache(None)
def mons(n):
    if n < 0:
        return ()
    return tuple(map(sum, itertools.combinations_with_replacement(x, n)))


@lru_cache(None)
def mono(k, u):
    v = u ^ (k & 3)
    return x[v], sign(v & (k >> 2))


def term(z):
    return sum(x[i] for i in z)


@lru_cache(None)
def quartet(V):
    # determinant for a commuting plane is invariant up to nonzero scale under translation
    d = dict((term(z), v) for z, v in p.determinant((0, *V)))
    assert d
    return d


@lru_cache(None)
def quad(t):
    return {term(z): v for z, v in p.quad(t)}


@lru_cache(None)
def family(B, d, t):
    B = tuple(sorted(B))
    if d == 4:
        return 0, tuple(tuple(({0: 1} if i == j else {}) for i in J) for j in J)
    if d == 1:
        K = [a for a in range(16) if all(p.trans(a ^ s) or a ^ s == t for s in B)]
        if K:
            U = K[:1]
        else:
            T = next(T for T in combinations(B, 3) if not sieve.local(T, t))
            assert not p.anti(T[0] ^ T[1], T[0] ^ T[2])
            col = []
            for k in J:
                dct = Counter()
                for L in itertools.permutations(i for i in J if i != k):
                    a = 0
                    v = (-1) ** (k + sum(i > j for i, j in combinations(L, 2)))
                    for s, i in zip(T, L):
                        b, q = mono(s, i)
                        a += b
                        v *= q
                    dct[a] += v
                col.append({k: v for k, v in dct.items() if v})
            assert any(col)
            return 3, (tuple(col),)
    else:
        need = 4 - d
        U = [a for a in range(16) if all(p.trans(a ^ s) for s in B[:need])]
        assert len(U) == (2 if d == 2 else 6)
    return 1, tuple(tuple(dict([mono(a, i)]) for i in J) for a in U)


@lru_cache(None)
def reduction(n, t, V):
    # Return map on homogeneous polynomials modulo known vanishing relations.
    # Values at every allowed spinor annihilate the whole ideal in this degree.
    A = mons(n)
    I = {a: j for j, a in enumerate(A)}
    rows = []
    for D, d in [(quad(t), 2)] if t >= 0 else []:
        for shift in mons(n - d):
            v = [0] * len(A)
            for u, c in D.items():
                v[I[u + shift]] = c
            rows.append(v)
    for P in V:
        D = quartet(P)
        for shift in mons(n - 4):
            v = [0] * len(A)
            for u, c in D.items():
                v[I[u + shift]] = c
            rows.append(v)
    if not rows:
        return None
    out = rnull(rows, len(A))
    return {u: out[i] for u, i in I.items()}


def prange(P, Q, n, t, V, same):
    K = reduction(n, t, V)
    T = defaultdict(Counter)
    for u, v in indices:
        for i, j, s in [(u, v, 1), (v, u, -1)] if same else [(u, v, 1)]:
            for m, y in P[i].items():
                for k, z in Q[j].items():
                    T[x[u ^ v] + m + k][4 * u + v] += y * z * s
    if K is None:
        return [[D.get(i, 0) for i in range(16)] for D in T.values()]
    M = [[0] * 16 for _ in next(iter(K.values()))]
    for k, D in T.items():
        for j, b in enumerate(K[k]):
            if b:
                for i, y in D.items():
                    M[j][i] += b * y
    return [v for v in M if any(v)]


@lru_cache(5000)
def poly(A, B, da, db, t, AA, BB, same, extra):
    r = P = block(AA, BB, same)
    V = tuple(sorted(set(extra) | set(p.full_tests(A)[1]) | set(p.full_tests(B)[1])))
    m, L = family(A, da, t)
    n, R = family(B, db, t)
    if m == n == 1 and da == db == 1 and not V:
        return r
    F = []
    for i, U in enumerate(L):
        for j, W in enumerate(R):
            if same and i >= j:
                continue
            F.extend(prange(U, W, m + n + 1, t, V, same))
    return restrict(P, transpose(rnull(F)))


class Cells:
    def __init__(self, case, refine=False, active=()):
        self.case = case
        self.active = active
        i, key, t, D, A, C, N, Z = case
        X, S, H, self.R = context(key)
        self.B = {f: complete(X[f], t, C[f]) for f in D}
        self.basis = {}
        self.ofs = {}
        self.d = Counter()
        self.groups = defaultdict(list)
        self.ids = {}
        self.t, self.D, self.A, self.C = t, D, A, C
        self.key, self.N, self.Z = key, N, Z
        for f in sorted(D):
            for h in sorted(A[f]):
                if f > h:
                    continue
                B, G = self.B[f], self.B[h]
                W = block(B, G, f == h)
                if refine:
                    a, b = tuple(sorted(X[f])), tuple(sorted(X[h]))
                    W = poly(a, b, D[f], D[h], t, B, G, f == h, tuple(active))

                    def augment(v):
                        target = lines(X[v], active)
                        if target is None:
                            return self.B[v]
                        offset, V = target
                        return tuple(sorted(set(self.B[v]) | {offset ^ j for j in (0, *V)}))

                    if lines(a, active) or lines(b, active):
                        full = block(augment(f), augment(h), f == h)
                        W = restrict(W, transpose(rnull(transpose(full))))
                if not width(W):
                    continue
                self.basis[f, h] = W
                self.groups[f ^ h].append((f, h))
                start = self.d[f ^ h]
                self.ofs[f, h] = start
                self.d[f ^ h] += width(W)
                for r, s in indices:
                    row = [(start + j, x) for j, x in enumerate(W[4 * r + s]) if x]
                    self.ids[f, h, r, s] = row
                    if f != h:
                        self.ids[h, f, s, r] = [(j, -x) for j, x in row]
        self.n = 0
        self.offset = {}
        for h, k in sorted(self.d.items()):
            self.offset[h] = self.n
            self.n += k * (k + 1) // 2

    def add(self, L, f, g, u, v, F, G, U, V, coef=1):
        a = self.ids.get((f, g, u, v))
        b = self.ids.get((F, G, U, V))
        if not a or not b:
            return
        check(f ^ g == F ^ G, "syndrome of a matrix entry")
        for i, t in a:
            for j, w in b:
                L[rowm(self, f ^ g, i, j)] += t * w * coef

    def trace(self):
        L = Counter()
        for f in self.D:
            for g in self.A[f]:
                for u, v in indices:
                    self.add(L, f, g, u, v, f, g, u, v)
        return L


def rowm(m, h, i, j):
    a = max(i, j)
    return m.offset[h] + a * (a + 1) // 2 + min(i, j)
