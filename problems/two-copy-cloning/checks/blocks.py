#!/usr/bin/env python3
"""Exact finite verification for block permutations in two-copy cloning.

No files, solver or external modules are used. All matrix entries are
scaled by 16 and represented in Z[s], s^3 = 2*s^2 + 17*s - 2.
"""

from collections import Counter
from functools import lru_cache
from itertools import product

GAP_DEN = 16
ZERO = (0, 0, 0)
WIDTH = 10**12
LOW = 5197042499290
HIGH = LOW + 1
G = range(4)
ADDRESSES = tuple(product(G, repeat=2))
TABLES = tuple(product(G, repeat=4))
SWAP = (0, 2, 1, 3)


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def mul(x, y):
    a, b, c = x
    d, e, f = y
    p = c * f
    q = b * f + c * e + 2 * p
    return (
        a * d - 2 * q,
        a * e + b * d - 2 * p + 17 * q,
        a * f + b * e + c * d + 17 * p + 2 * q,
    )


def signpoly(x):
    """Return the proved sign; stop on any inconclusive enclosure."""
    if x == ZERO:
        return 0
    a, b, c = x
    l = (
        a * WIDTH * WIDTH
        + min(b * LOW, b * HIGH) * WIDTH
        + min(c * LOW**2, c * HIGH**2)
    )
    u = (
        a * WIDTH * WIDTH
        + max(b * LOW, b * HIGH) * WIDTH
        + max(c * LOW**2, c * HIGH**2)
    )
    require(l > 0 or u < 0, ("inconclusive", x))
    return 1 if l > 0 else -1


def psd(matrix):
    """Use positive proper leading minors and a nonnegative determinant."""
    n = len(matrix)

    @lru_cache(None)
    def minor(cols):
        if not cols:
            return (1, 0, 0)
        i = len(cols) - 1
        a, b, c = 0, 0, 0
        for j, k in enumerate(cols):
            val = matrix[i][k]
            if val != ZERO:
                g, h, l = mul(val, minor(cols[:j] + cols[j + 1 :]))
                s = 1 - 2 * ((i + j) % 2)
                a += s * g
                b += s * h
                c += s * l
        return (a, b, c)

    for k in range(1, n + 1):
        s = signpoly(minor(tuple(range(k))))
        if s < 0 or (s == 0 and k < n):
            return -1
    return s


def shift(t, u):
    return tuple(t[a ^ u] ^ u for a in G)


def transpose(t):
    return tuple(SWAP[t[SWAP[a]]] for a in G)


@lru_cache(None)
def price(t, k, a):
    """Oriented local table. The tested coordinate goes first."""
    r = shift(t, a)
    if k == 1:
        r = transpose(r)
    h, i, j, l = r
    corner = (h, i, j) == (0, 3, 3)
    neighbour = h == 1 and j == 2 and l == 1
    other = h == 2 and i == 1 and l == 2
    if corner:
        d = (-71, -6, 4)
    elif neighbour:
        d = (-143, -14, 8)
    elif other:
        d = (0, 2, 0)
    else:
        d = ([8, 2 * int(j == 2), 8 * int(i == 1), -2 * int(i == 1)][h], 0, 0)
    if corner or neighbour:
        off = 7
    elif h < 2 and j >= 2:
        off = 2 if h == 1 and j == 3 else 4
    else:
        off = 0
    return d, off, corner


def local_matrix(t, u):
    """Construct the quadratic part of one site's scaled deficit."""
    M = [[ZERO] * 32 for _ in range(32)]
    plus = []
    minus = []
    endpoints = [[] for _ in G]
    opposite = [[] for _ in G]
    for a, b in ADDRESSES:
        i = 4 * a + b
        labels = ((t[a] & 2) + (u[b] & 1), (u[b] & 2) + (t[a] & 1))
        if labels[0] == labels[1]:
            M[i][i + 16] = M[i + 16][i] = (-16, 0, 0)
        for k, z in enumerate(labels):
            j = i + 16 * k
            M[j][j] = (0, 4, 0)
            if z == a:
                endpoints[b].append(j)
            if z == b:
                opposite[a].append(j)
            for word, r, slot, mult in ((t, a, k, 4), (u, b, 1 - k, 1)):
                d, off, corner = price(word, slot, r)
                s = 1 - 2 * (((z ^ r) >> slot) & 1)
                w = j ^ (mult * (2 - slot))
                M[j][j] = add(M[j][j], tuple(s * h for h in d))
                M[j][w] = add(M[j][w], (s * off, 0, 0))
                if corner:
                    (plus if s > 0 else minus).append((j, w))
    for left, right in zip(endpoints, opposite):
        for rows in (left, right):
            for i, j in product(rows, repeat=2):
                M[i][j] = add(M[i][j], (2, -1, 0))
        for i, j in product(left, right):
            M[i][j] = add(M[i][j], (16, 2, -1))
            M[j][i] = add(M[j][i], (16, 2, -1))
    return M, plus, minus


def components(M, plus, minus):
    edges = [set() for _ in M]
    for i, row in enumerate(M):
        for j, v in enumerate(row):
            if v != ZERO:
                require(v == M[j][i], "asymmetry")
                edges[i].add(j)
    for i, j in plus + minus:
        edges[i].add(j)
        edges[j].add(i)
    unseen = set(range(len(M)))
    while unseen:
        stack = [min(unseen)]
        comp = set()
        while stack:
            i = stack.pop()
            if i not in comp:
                comp.add(i)
                stack.extend(edges[i] - comp)
        unseen -= comp
        I = sorted(comp)

        def pairs(p):
            return tuple((I.index(i), I.index(j)) for i, j in p if i in comp)

        yield (
            tuple(I),
            tuple(tuple(M[i][j] for j in I) for i in I),
            pairs(plus),
            pairs(minus),
        )


def choice_cost(pairs, n, polarity):
    for keep in product((0, 1), repeat=len(pairs)):
        v = [0] * n
        for pick, (i, j) in zip(keep, pairs):
            v[i] += pick * polarity
            v[j] -= 3 * pick * polarity
        yield v


def allowed_vectors(t, u):
    """Vectors in the 32 coordinates, with entries in Z[s]."""

    def corner(t):
        return [a for a in G if shift(t, a)[:3] == (0, 3, 3)]

    T, U = corner(t), corner(u)
    require(len(T) <= 1 and len(U) <= 1, "nonunique centre")
    if not T or not U:
        return []
    c, d = T[0], U[0]
    if c == d:
        z = {}
        for k in range(2):
            for a, b in ADDRESSES:
                j = 16 * k + 4 * a + b
                if a in (c, c ^ (2 - k)) and b in (c, c ^ (1 + k)):
                    z[j] = (0, 1, 0)
                if a == c ^ (1 + k) and b == c ^ (2 - k):
                    z[j] = (2, 0, 0)
        require(len(z) == 10, "centre pattern")
        return [z]
    if c ^ d == 3:
        return [{16 * k + 4 * (c ^ (1 + k)) + (d ^ (2 - k)): (1, 0, 0)} for k in (0, 1)]
    return []


def subtract_shift(A, n):
    return [
        [
            add(tuple(GAP_DEN * k for k in A[i][j]), (-int(i == j), 0, 0))
            for j in range(n)
        ]
        for i in range(n)
    ]


def kills(A, ray):
    if not ray:
        return False
    for row in A:
        x = ZERO
        for r, z in zip(row, ray):
            x = add(x, mul(r, z))
        if x != ZERO:
            return False
    return True


@lru_cache(None)
def cover(M, plus, minus, ray):
    n = len(M)
    for a in choice_cost(plus, n, 1):
        null = 0
        for b in choice_cost(minus, n, -1):
            A = [list(r) for r in M]
            for i in range(n):
                A[i][i] = add(A[i][i], (a[i] + b[i], 0, 0))
            if kills(A, ray):
                # The leading principal block on n-1 coordinates is
                # bounded below by the gap. Interlacing handles the rest.
                if n > 1 and psd(subtract_shift(A, n - 1)) != 1:
                    break
                null += 1
            elif psd(subtract_shift(A, n)) != 1:
                break
        else:
            return 2 ** len(minus), null, int(any(a))
    return None


def representatives():
    seen = set()
    for t, u in product(TABLES, repeat=2):
        if (t, u) in seen:
            continue
        for a, b in [(t, u), (transpose(t), transpose(u))]:
            for v in G:
                p, q = shift(a, v), shift(b, v)
                seen.update([(p, q), (q, p)])
        yield t, u
    require(len(seen) == 4**8, "table coverage")


def main():
    f = lambda n: n**3 - 2 * n * n * WIDTH - 17 * n * WIDTH**2 + 2 * WIDTH**3
    require(5 * WIDTH < LOW < HIGH and f(LOW) < 0 < f(HIGH), "root interval")
    # The two coefficients of the endpoint inverse, multiplied by 16.
    require(mul((0, 1, 0), (-2, 1, 0)) == add((16, 0, 0), (-16, -2, 1)), "inverse")
    require(mul((0, 1, 0), (-16, -2, 1)) == (-2, 1, 0), "inverse")
    counts = Counter()
    sites = checked = singular = used = 0
    for t, u in representatives():
        sites += 1
        rays = allowed_vectors(t, u)
        for ids, M, p, q in components(*local_matrix(t, u)):
            counts[len(M)] += 1
            choices = [tuple(v[i] for i in ids) for v in rays if set(v) == set(ids)]
            require(len(choices) <= 1, "multiple rays")
            res = cover(M, p, q, choices[0] if choices else ())
            require(res is not None, ("uncovered", t, u, ids, p, q))
            checked += res[0]
            singular += res[1]
            used += res[2]
        if not sites % 1000:
            print("representatives checked", sites, flush=True)
    require(sum(i * c for i, c in counts.items()) == 32 * sites, "dimension total")
    print("table pairs", 4**8, "representatives", sites)
    print("components by size", dict(sorted(counts.items())))
    print("PSD tests for the chosen bounds", checked, "singular", singular)
    print("components using a nonzero positive part", used)
    print(f"all local inequalities verified with scaled gap 1/{GAP_DEN}")


if __name__ == "__main__":
    main()
