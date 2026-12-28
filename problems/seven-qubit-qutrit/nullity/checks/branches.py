"""Commuting planes, product rotations and the compatibility of nonzero minors."""

from itertools import combinations, product
from collections import defaultdict
from functools import lru_cache
import pauli as p
import sieve as s
from pauli import check, parity
from sieve import context, planes, cost, predicted, width, BOTH, ALL


def pair(a, b):
    return (a, b) if a <= b else (b, a)


def edges(y):
    return {pair(f, h) for f in y.dim for h in y.adjacent[f]}


def linked(e, f, S):
    a, b = e
    c, d = f
    return (pair(a, c) in S and pair(b, d) in S) or (pair(a, d) in S and pair(b, c) in S)


def small(y, L, possible):
    """The endpoints of any nonzero minor span the two-dimensional row space."""
    X, _, H, _ = context(y.key)
    links = set(possible)
    V = {f: planes(X[f]) for f in y.dim}

    def enough(W):
        return width(W, H) in BOTH and all(any(v in V[f] for f in W) for v in L)

    while links:
        nodes = set().union(*links)
        if not enough(nodes):
            return
        adj = {a: {b for b in nodes if pair(a, b) in links} for a in nodes}
        valid = {(a, b) for a, b in links if enough(adj[a] | adj[b])}
        if valid == links:
            return y._replace(dim={a: y.dim[a] for a in sorted(nodes)}, adjacent=adj)
        links = valid


@lru_cache(None)
def locate(V, t):
    A, B = p.axes(t)
    L = tuple(next(j for j in B if a ^ j in V) for a in A)
    check(len(set(L)) == 3, "matching of the qubit axes")
    return L


def joint(y, L):
    if not L:
        return True
    X, S, H, R = context(y.key)
    if any(len(set(V) & S) > 1 or S - set(V) for V in L):
        return False
    for V, U in combinations(L, 2):
        if set(V) & set(U) and set(V + U) <= set(R):
            return False
    if y.t < 0:
        return True
    if S:
        return False
    G, F = p.axes(y.t)
    I = [x for x in G if x in y.positive]
    J = [x for x in F if x in y.positive]
    check(len(I) >= 2 and len(J) >= 2, "non-eigen axes")
    maps = [locate(V, y.t) for V in L]
    if any((a in I) != (b in J) for W in maps for a, b in zip(G, W)):
        return False
    sizes = [sum(a != b for a, b in zip(u, v)) for u, v in combinations(maps, 2)]
    if 2 in sizes and len(I) != 2:
        return False
    if 3 in sizes and len(I) != 3:
        return False
    if sizes:
        n = len(I)
        v = n * sum(cost(R, a) for a in I + J) + sum(cost(R, a ^ b) for a, b in product(I, J))
        return v * 2000 < 1411 * n * n
    A = [(a, b) for a, b in zip(G, maps[0]) if a in I]
    # The weighted sum is quadratic on the simplex of squared axes.
    m = min(
        cost(R, a) + cost(R, b) + cost(R, c) + cost(R, d) + cost(R, a ^ d) + cost(R, b ^ c)
        for (a, b), (c, d) in product(A, repeat=2)
    )
    return 1000 * m < 1411


def lines(B, L):
    for V in L:
        for b in sorted(B):
            if sum((b ^ u) in B for u in (0, *V)) >= 3:
                return b, V


def keep(y, T):
    return y._replace(
        dim={f: y.dim[f] for f in sorted(T)}, adjacent={f: y.adjacent[f] & T for f in T}
    )


def conditional(y, L):
    X, S, H, R = context(y.key)
    T = {f for f in y.dim if planes(X[f]) <= set(L)}
    targets = {f: lines(X[f], L) for f in T}
    while T:
        n = len(T)
        for a in R.keys() & y.positive:
            for h, z in R[a]:

                def test(f):
                    if targets[f] is not None:
                        b, P = targets[f]
                        if a not in P:
                            return 0
                        if y.t >= 0 and p.anti(a, b) == parity(f & h):
                            return -1
                        return None
                    e = predicted(tuple(sorted(X[f])), y.t)
                    if a in e:
                        return (-1) ** (e[a] ^ parity(f & h))

                r = {f: test(f) for f in T}
                if None not in r.values():
                    T = {f for f in T if r[f] == 1}
        T = {f for f in T if y.adjacent[f] & T}
        if width(T, H) not in BOTH:
            return
        if n == len(T):
            break
    if T and set(L) == set().union(*(planes(X[f]) for f in T)):
        return keep(y, T)


def divide(rows):
    X = context(rows[0].key)[0]
    groups = defaultdict(list)
    for y in rows:
        P = sorted(set().union(*(planes(X[f]) for f in y.dim)))
        for n in range(len(P) + 1):
            for L in combinations(P, n):
                if joint(y, L):
                    q = conditional(y, L)
                    if q:
                        groups[L].append(q)
    return [(L, s.join(G)) for L, G in sorted(groups.items())]


def rotate(y):
    """Choose one transverse zero per physical single, after sign pruning."""
    A, B = p.axes(y.t)
    S = context(y.key)[1]
    check(S and S <= set(A + B), "rotating local axes")
    local, missing = [], []
    for T in (A, B):
        if S.intersection(T):
            check(len(S.intersection(T)) == 1, "one axis per virtual qubit")
            z = min(set(T) - S)
            local.append((set(T) - {z}) | {0})
            missing.append({z})
        else:
            local.append((set(T) & y.positive) | {0})
            missing.append(set(T) & y.zero)
    N = frozenset(a ^ b for a, b in product(*local))
    Z = frozenset(a ^ b for a in (0, *A) for b in (0, *B) if a in missing[0] or b in missing[1])
    return y._replace(positive=N, zero=Z)


def complete_choices(y):
    r = rotate(y)
    if len(r.zero) == 7:
        yield r
        return
    check(len(r.zero) == 4, "rotated pattern")
    A, B = p.axes(y.t)
    if not r.zero.intersection(A):
        A, B = B, A
    for z in [None, *B]:
        V = r.zero if z is None else r.zero | frozenset(z ^ u for u in (0, *A))
        if not r.positive & V:
            yield r._replace(positive=ALL - V, zero=V)
