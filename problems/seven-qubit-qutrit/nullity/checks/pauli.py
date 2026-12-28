"""Virtual Pauli geometry and graph coordinates from the earlier pure-code
paper. This calculation keeps nonzero expectation values.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
BITS = tuple(1 << i for i in range(7))
ROOTS = (103864, 104020, 104096)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def parity(a):
    return a.bit_count() % 2


def anti(i, j):
    return parity(((i >> 2) & j & 3) ^ ((j >> 2) & i & 3))


def trans(i):
    return parity((i >> 2) & i)


EVEN = tuple(i for i in range(16) if not trans(i))
LINES = tuple(
    (i, j, i ^ j) for i, j in combinations(range(1, 16), 2) if j < i ^ j and not anti(i, j)
)
check(len(LINES) == 15 and len(EVEN) == 10, "small Pauli geometry")


@lru_cache(None)
def axes(t):
    """The six axes reversed by P_t times complex conjugation."""
    U = [x for x in range(1, 16) if trans(x) ^ anti(t, x)]
    a = U[0]
    A = tuple(x for x in U if x == a or anti(a, x))
    B = tuple(x for x in U if x not in A)
    for group in (A, B):
        check(
            len(group) == 3 and group[2] == group[0] ^ group[1] and anti(group[0], group[1]),
            "qubit axes",
        )
    check(all(not anti(x, y) for x in A for y in B), "commuting qubits")
    check({t ^ x ^ y for x in A for y in B} == set(EVEN) - {t}, "other quadrics")
    return A, B


def reduced(Q):
    row = [(m, v) for m, v in sorted(Q.items()) if v]
    if not row:
        return ()
    g = gcd(*(v for m, v in row))
    if row[0][1] < 0:
        g = -g
    return tuple((m, v // g) for m, v in row)


def quad(t):
    C = Counter()
    for u in range(4):
        C[tuple(sorted((u, u ^ (t & 3))))] += (-1) ** parity((t >> 2) & u)
    return reduced(C)


def times(S, T):
    C = Counter()
    for m, c in S:
        for n, d in T:
            C[tuple(sorted(m + n))] += c * d
    return reduced(C)


def determinant(P):
    C = Counter()
    for r in permutations(range(4)):
        a = sum(i > j for i, j in combinations(r, 2))
        x = tuple((u ^ p) & 3 for u, p in zip(r, P))
        a += sum(parity((p >> 2) & i) for p, i in zip(P, x))
        C[tuple(sorted(x))] += (-1) ** a
    return reduced(C)


def catalogue():
    tags = {}
    products = {times(quad(s), quad(t)): (s, t) for s in EVEN for t in EVEN if s <= t}
    check(len(products) == 55, "symmetric quadratic products")
    counts = Counter()
    for U in combinations(range(16), 4):
        h = determinant(U)
        if not h:
            counts["zero"] += 1
        elif h in products:
            counts["product"] += 1
            tags[U] = ("product", products[h])
        else:
            A = tuple(sorted(x ^ U[0] for x in U[1:]))
            check(A in LINES, "affine plane")
            tags[U] = ("plane", A)
            counts["plane"] += 1
    check(counts == {"zero": 240, "product": 1520, "plane": 60}, "quartic counts")
    return tags


@lru_cache(None)
def determinants():
    return catalogue()


@lru_cache(None)
def full_tests(B):
    """A product q_i q_j is nonzero unless the exceptional index is i or j.
    No exceptional index is represented by -1."""
    bad = None
    planes = set()
    for P in combinations(B, 4):
        value = determinants().get(P)
        if value is None:
            continue
        k, a = value
        if k == "product":
            bad = set(a) if bad is None else bad.intersection(a)
            if not bad:
                break
        else:
            planes.add(a)
    return bad, tuple(planes)


def full(B, t, low):
    bad, planes = full_tests(tuple(sorted(B)))
    if bad is not None and t not in bad:
        return True
    for V in planes:
        if len(low.intersection(V)) >= 2:
            return True
        if t >= 0 and any(set(A).intersection(V) for A in axes(t)):
            return True
    return False


@lru_cache(None)
def graph(g):
    A = [0] * 7
    for i, j in combinations(range(7), 2):
        if (g >> (j * (j - 1) // 2 + i)) & 1:
            A[i] |= 1 << j
            A[j] |= 1 << i
    return [sum(1 << j for j, a in enumerate(A) if parity(a & x)) for x in range(128)]


@lru_cache(None)
def errors(g):
    A = graph(g)
    return sorted(
        ((x | z).bit_count(), A[x] ^ z, x)
        for x in range(128)
        for z in range(128)
        if (x | z).bit_count() <= 2
    )


def space(g, a, b):
    return [(i, y) for i, y in enumerate(graph(g)) if not parity(i & a) and not parity(i & b)]


def project(a, b):
    S = (0, a, b, a ^ b)
    offsets = []
    for u in range(128):
        f = min(u ^ i for i in S)
        offsets.append((f, S.index(f ^ u)))
    return offsets


def blocks(g, a, b):
    """Computational coordinates of one two-qubit fibre at a time."""
    offsets = project(a, b)
    X = {u: set() for u, i in offsets}
    single = set()
    for w, s, t in errors(g):
        f, h = offsets[s]
        k = h + 4 * parity(a & t) + 8 * parity(b & t)
        X[f].add(k)
        if not f and w == 1:
            single.add(k)
    check(len(X) == 32 and len(errors(g)) == 211 and 0 not in single, "low images")
    s, i = offsets[127 ^ graph(g)[127]]
    return X, single, (s, i + 4 * parity(a) + 8 * parity(b))


def restrictions(key):
    """At a fixed check basis, record the unordered local binary column spaces."""
    base, span = [], {0}
    for x, y in space(*key):
        if x not in span:
            base.append((x, y))
            span.update([u ^ x for u in span])
    check(len(base) == 5, "check basis")
    T = []
    for b in BITS:
        p = sum(1 << i for i, (x, y) in enumerate(base) if x & b)
        q = sum(1 << i for i, (x, y) in enumerate(base) if y & b)
        T.append(tuple(sorted({0, p, q, p ^ q})))
    return T
