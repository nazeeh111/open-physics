"""Incompatible transitions and intersections of missing outcome hyperplanes."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
import pauli as p
import sieve as g
from cells import J, sign
from branches import lines, planes
from pauli import check


# Gaussian integers are represented by a small immutable class.
class GI:
    __slots__ = "a", "b"

    def __init__(self, a, b=0):
        self.a = a
        self.b = b

    def __add__(self, t):
        if isinstance(t, int):
            return GI(self.a + t, self.b)
        return GI(self.a + t.a, self.b + t.b)

    __radd__ = __add__

    def __neg__(self):
        return GI(-self.a, -self.b)

    def __sub__(self, t):
        return self + (-t)

    def __mul__(self, t):
        if isinstance(t, int):
            return GI(self.a * t, self.b * t)
        return GI(self.a * t.a - self.b * t.b, self.a * t.b + self.b * t.a)

    __rmul__ = __mul__

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, t):
        return not (self - t)

    def __hash__(self):
        return hash(self.a) if not self.b else hash((self.a, self.b))

    def __repr__(self):
        return f"({self.a},{self.b})" if self.b else str(self.a)

    def conj(self):
        return GI(self.a, -self.b)

    def norm(self):
        return self.a * self.a + self.b * self.b


I = GI(0, 1)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), GI(0))


def inner(u, v):
    return dot([x.conj() for x in u], v)


def fixed(v):
    a = next((x for x in v if x), None)
    if a is None:
        return
    w = [x * a.conj() for x in v]
    d = gcd(*(t for x in w for t in (x.a, x.b)))
    return tuple(GI(x.a // d, x.b // d) for x in w)


def comb(v, w, a, b):
    return tuple(x * a + y * b for x, y in zip(v, w))


def apply(x, v):
    return tuple(sign((i ^ (x & 3)) & (x >> 2)) * v[i ^ (x & 3)] for i in J)


def act(x, v):
    return tuple(I * u for u in apply(x, v)) if p.trans(x) else apply(x, v)


def unit(k):
    return tuple(GI(int(i == k)) for i in J)


all4 = tuple(unit(k) for k in J)


@lru_cache(None)
def rays(P):
    u, v, w = P
    out = []
    for s, t in product((1, -1), repeat=2):
        for A in all4:
            B = comb(A, act(u, A), 1, s)
            C = comb(B, act(v, B), 1, t)
            if any(C):
                out.append(fixed(C))
                break
    assert len(out) == 4 and all(not inner(a, b) for a, b in combinations(out, 2))
    return tuple(out)


@lru_cache(None)
def cut(U, v):
    a = [inner(v, x) for x in U]
    if not any(a):
        return U
    i = next(j for j, y in enumerate(a) if y)
    return tuple(fixed(comb(x, U[i], a[i], -a[j])) for j, x in enumerate(U) if j != i)


def vals(v):
    return [inner(v, act(s, v)) for s in range(16)]


def testword(k, t, x, Z, N):
    r = vals(x)
    assert all(not a.b for a in r)
    b = r[0].a ** 2
    a = [q.a * q.a for q in r]
    assert sum(a) == 4 * b
    if b in a[1:]:
        return "eigen"
    if any((not dot(x, apply(j, x))) != (j == t) for j in p.EVEN):
        return "quad"
    if any(not a[j] for j in N) or any(a[j] for j in Z):
        return "means"
    R = g.context(k)[3]
    p1 = sum(a[s] for s in R for u, v in R[s] if (u | v).bit_count() == 1)
    p2 = sum(a[s] for s in R for u, v in R[s] if (u | v).bit_count() == 2)
    if 2000 * (2 * p1 + p2) >= 1411 * b:
        return "mass"
    if not p1 + p2:
        return "pure"
    return "ok"


def check2(k, t, U, Z, N):
    if len(U) == 1:
        return testword(k, t, U[0], Z, N)
    for j in p.EVEN:
        if j != t and all(not dot(v, apply(j, w)) for v in U for w in U):
            return "quad"
    if any(all(not inner(v, act(j, w)) for v in U for w in U) for j in N):
        return "means"
    R = g.context(k)[3]
    if all(all(not inner(v, act(j, w)) for v in U for w in U) for j in R):
        return "pure"
    return "ok"


def frames(y, L):
    i, k, t, D, A, C, N, Z = y
    sets = {all4}
    seen = Counter()
    for P in L:
        steps = set()
        for U in sets:
            for v in rays(P):
                W = cut(U, v)
                if not W:
                    seen["empty"] += 1
                    continue
                test = check2(k, t, W, Z, N)
                if test != "ok":
                    seen[test] += 1
                    continue
                steps.add(W)
        sets = steps
    return sorted(sets, key=repr), dict(seen)


def conflict(V, b, W, c, ops, h):
    for x in rays(V):
        for y in rays(W) if V != W else [x]:
            one = apply(b, x)
            two = apply(c, y)
            phases = []
            for z, j in ops:
                t = inner(two, apply(j, one))
                if t:
                    phases.append(t * I if p.parity(z & h) ^ p.trans(j) else t)
            if not any((a * u.conj()).b for a, u in combinations(phases, 2)):
                return False
    return True


def probe(y, L):
    i, k, t, D, A, C, N, Z = y
    X, S, H, R = g.context(k)
    W = {f: lines(X[f], L) for f in D}
    must = {
        f
        for f in D
        if g.width(set(D) - {f}, H) not in ("open", "shared")
        or any(not any(l in planes(X[b]) for b in D if b != f) for l in L)
    }
    for f, q in combinations(sorted(must), 2):
        if W[f] is None or W[q] is None:
            continue
        if any((b ^ f ^ q) in D for b in D if b not in (f, q)):
            continue
        b, V = W[f]
        c, P = W[q]
        if conflict(V, b, P, c, g.data(k)[f ^ q], f ^ q):
            return f, q


def run(y, L):
    pair = probe(y, L)
    if pair:
        return ["phases", list(pair)]
    survivors, counts = frames(y, L)
    check(not survivors, ("missing outcomes", y.key, y.t, L, counts))
    return ["intersection", counts]
