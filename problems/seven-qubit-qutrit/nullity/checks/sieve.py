"""Necessary conditions on two companion columns for one reference word."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from math import gcd
from typing import NamedTuple
import pauli as p
from pauli import check, parity

ALL = frozenset(range(16))
BOTH = ("open", "shared")


class Case(NamedTuple):
    number: int
    key: tuple
    t: int
    dim: dict
    adjacent: dict
    skew: dict
    positive: frozenset
    zero: frozenset


def representatives():
    cases = []
    for row in (p.HERE / "spaces.txt").read_text().splitlines():
        n, g, a, b = map(int, row.split())
        check(n == len(cases) and 0 < a < b < a ^ b < 128, "space label")
        cases.append((g, a, b))
    check(len(set(cases)) == len(cases) == 198, "check spaces")
    return cases


@lru_cache(None)
def context(key):
    g, a, b = key
    X, S, _ = p.blocks(g, a, b)
    H = p.space(*key)
    check(
        len(H) == 32 and all((u | v).bit_count() >= 3 for u, v in H if u),
        "independent checks with no low member",
    )
    R = defaultdict(list)
    A = p.graph(g)
    for w, d, z in p.errors(g):
        if d in (0, a, b, a ^ b) and w:
            k = (0, a, b, a ^ b).index(d) + 4 * parity(z & a) + 8 * parity(z & b)
            R[k].append((z, A[z] ^ d))
    check(set(R) == X[0] - {0}, "virtual actions at zero")
    return X, S, H, dict(R)


@lru_cache(None)
def data(key):
    g, a, b = key
    pos = p.project(a, b)
    cells = [f for f, k in pos if not k]
    check(
        len(cells) == 32 and all(pos[f ^ r][0] == f ^ r for f, r in product(cells, repeat=2)),
        "linear complement",
    )
    E = defaultdict(list)
    for w, s, z in p.errors(g):
        f, h = pos[s]
        k = h + 4 * parity(a & z) + 8 * parity(b & z)
        if f:
            E[f].append((z, k))
    check(
        sum(map(len, E.values())) + sum(map(len, context(key)[3].values())) == 210,
        "physical errors",
    )
    return dict(E)


def width(U, H):
    if not U:
        return "empty"
    common = 0
    for h, z in H:
        if not h:
            continue
        signs = {parity(h & f) for f in U}
        if signs == {0}:
            if (h | z).bit_count() != 5:
                return "common"
            common += 1
        elif signs == {1} and (h | z).bit_count() == 3:
            return "parity"
    if common > 1:
        return "common"
    return "shared" if common else "open"


def splits(t):
    return set().union(*p.axes(t)) if t >= 0 else set()


def local(T, t):
    if t < 0:
        return False
    q = next(iter(T))
    return any({u ^ q for u in T} <= set(P) | {0} for P in p.axes(t))


def dimension(B, t):
    if len(B) <= 2:
        return 4 - len(B)
    return 2 if local(B, t) else 1


def planes(B):
    return frozenset(p.full_tests(tuple(sorted(B)))[1])


def cost(R, s):
    return sum(2 if (x | y).bit_count() == 1 else 1 for x, y in R.get(s, ()))


def impossible(V, key, t):
    _, S, _, R = context(key)
    if t < 0 and S - set(V):
        return True
    W = [cost(R, s) for s in V]
    return min(W) > 0 and sum(Fraction(1, u) for u in W) * 1411 <= 2000


@lru_cache(None)
def translated(B, t):
    for T in combinations(B, 3):
        if not local(T, t):
            for u in range(16):
                if all(p.trans(u ^ a) for a in T):
                    return u
    return None


@lru_cache(None)
def predicted(B, t):
    """Exponent of the sign multiplying a virtual expectation."""
    u = translated(B, t)
    if u is not None:
        return {s: p.trans(s) ^ p.anti(u, s) for s in range(1, 16)}
    result = {}
    if t >= 0:
        A, D = p.axes(t)
        # A repeated coordinate fixes that factor in the orthogonal line.
        for P, Q in ((A, D), (D, A)):
            if any(a ^ b in Q for a, b in combinations(B, 2)):
                a, b = next((a, b) for a, b in combinations(B, 2) if a ^ b in Q)
                for s in P:
                    result[s] = 1 ^ p.anti(s, a)
        if set(A) | set(D) <= result.keys():
            for a, b in product(A, D):
                result[a ^ b] = result[a] ^ result[b]
    return result


def in_span(v, columns):
    basis = {}
    for x in columns:
        while any(x):
            j = next(k for k, w in enumerate(x) if w)
            if j not in basis:
                g = gcd(*x)
                basis[j] = tuple(w // g for w in x)
                break
            q = basis[j]
            x = tuple(w * q[j] - u * x[j] for w, u in zip(x, q))
    while any(v):
        j = next(k for k, w in enumerate(v) if w)
        if j not in basis:
            return False
        q = basis[j]
        v = tuple(w * q[j] - u * v[j] for w, u in zip(v, q))
    return True


def forced_zero(reps, U):
    if len(reps) == 1 and sum(U.values()) >= 2:
        return False
    v = (1,) * len(reps)
    C = {f: tuple(1 - 2 * parity(f & h) for h, z in reps) for f in U}
    if not in_span(v, C.values()):
        return True
    return any(d == 1 and not in_span(v, (x for k, x in C.items() if k != f)) for f, d in U.items())


def patterns(t, S, R):
    if t < 0:
        # At least one low mean must be nonzero, by the pure theorem.
        for s in sorted(R):
            yield frozenset({0, s})
        return
    if S - splits(t) or any(p.anti(a, b) for a, b in combinations(S, 2)):
        return
    A, B = p.axes(t)
    for i in [-1] if S.intersection(A) else [-1, *A]:
        for j in [-1] if S.intersection(B) else [-1, *B]:
            N = frozenset(a ^ b for a in (0, *A) for b in (0, *B) if a != i and b != j)
            if N.intersection(R):
                yield N


def sign_tests(U, X, R, N, t):
    """Each pair gives a forbidden set and the cells of unknown sign."""
    tests = set()
    for s in set(R) & N:
        for n in [1, *range(2, len(R[s]) + 1, 2)]:
            for reps in combinations(R[s], n):
                bad, unknown = set(), set()
                for f in U:
                    e = predicted(tuple(sorted(X[f])), t).get(s)
                    v = sum(1 - 2 * parity(f & h) for h, z in reps)
                    if v and e is None:
                        unknown.add(f)
                    elif not v or v != n * (1 - 2 * e):
                        bad.add(f)
                if bad:
                    tests.add((frozenset(bad), frozenset(unknown)))
    return sorted(tests, key=lambda r: (sorted(r[0]), sorted(r[1])))


def trim(key, t, U, N):
    X, S, H, R = context(key)
    Z = set() if t < 0 else set(ALL - N)
    while True:
        if sum(U.values()) < 2 or width(U, H) not in BOTH:
            return
        n, k = len(U), len(Z)
        Z.update(s for s in R if s not in Z and forced_zero(R[s], U))
        if t < 0:
            J = set().union(*(V for V in p.LINES if not Z.intersection(V)))
            if any(not any(p.anti(a, b) for b in J) for a in range(1, 16)):
                return
            Z.update(ALL - {0} - J)
        if N & Z:
            return
        U = {f: d for f, d in U.items() if not p.full(X[f], t, Z)}
        for bad, W in sign_tests(U, X, R, N, t):
            if not W:
                U = {f: d for f, d in U.items() if f not in bad}
        if n == len(U) and k == len(Z):
            return U, frozenset(Z)


def links(key, t, U, N, Z):
    X, S, H, R = context(key)
    E = data(key)
    V = {f: translated(tuple(sorted(X[f])), t) for f in U}
    L = {f: {r for r in U if f != r or U[f] > 1} for f in U}
    tests = sign_tests(U, X, R, N, t)
    moves = []
    for f, r in combinations(U, 2):
        if V[f] is None or V[r] is None:
            continue
        h = f ^ r
        for z, k in E.get(h, ()):
            if V[f] ^ V[r] ^ k not in N:
                continue
            W = [
                (a, a ^ h)
                for a in U
                if a not in (f, r)
                and a ^ h in U
                and (V[a] is None or V[a ^ h] is None or V[a] ^ V[a ^ h] ^ k not in Z)
            ]
            moves.append((f, r, W))

    def discard(a, b):
        L[a].discard(b)
        L[b].discard(a)

    while True:
        n = sum(map(len, L.values()))
        for f in L:
            for bad, W in tests:
                if not L[f] & W:
                    for r in L[f] & bad:
                        discard(f, r)
        for f, r, W in moves:
            if r in L[f] and not any(a in L[f] and b in L[r] for a, b in W):
                discard(f, r)
        T = {f for f, w in L.items() if w}
        if width(T, H) not in BOTH:
            return
        if n == sum(map(len, L.values())):
            return {f: U[f] for f in sorted(T)}, {f: L[f] for f in sorted(T)}


def cases(number, key):
    X, S, H, R = context(key)
    if not R:
        return
    for t in [-1, *p.EVEN]:
        if t >= 0 and S - splits(t):
            continue
        D = {
            f: dimension(B, t)
            for f, B in X.items()
            if not p.full(B, t, set()) and not any(impossible(V, key, t) for V in planes(B))
        }
        if width(D, H) not in BOTH:
            continue
        rows = []
        for N in patterns(t, S, R):
            out = trim(key, t, D, N)
            if not out:
                continue
            U, Z = out
            reduced = links(key, t, U, N, Z)
            if reduced:
                U, L = reduced
                C = {f: translated(tuple(sorted(X[f])), t) for f in U}
                rows.append(Case(number, key, t, U, L, C, N, Z))
        if rows:
            yield rows


def join(rows):
    first = rows[0]
    cells = sorted(set().union(*(r.dim for r in rows)))
    D = {f: max(r.dim.get(f, 0) for r in rows) for f in cells}
    L = {f: set().union(*(r.adjacent.get(f, set()) for r in rows)) for f in cells}
    C = {f: next(r.skew[f] for r in rows if f in r.skew) for f in cells}
    N = frozenset.intersection(*(r.positive for r in rows))
    Z = frozenset.intersection(*(r.zero for r in rows))
    return Case(first.number, first.key, first.t, D, L, C, N, Z)


def record(r):
    return [
        r.number,
        list(r.key),
        r.t,
        [[f, r.dim[f], sorted(r.adjacent[f]), r.skew[f]] for f in sorted(r.dim)],
        sorted(r.positive),
        sorted(r.zero),
    ]


def groups():
    for i, key in enumerate(representatives()):
        yield from cases(i, key)


if __name__ == "__main__":
    stats = Counter()
    for rows in groups():
        stats["groups"] += 1
        stats["patterns"] += len(rows)
    print(dict(stats))
