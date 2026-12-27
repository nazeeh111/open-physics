"""Five commuting checks on one vector. Labels encode X^x Z^z with x low.
Operators are taken up to an overall phase. Each support search is exhaustive.
Only a surviving check space is transported to a designated representative.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from charts import check

ROOTS = (103864, 104020, 104052, 104096)
BITS = tuple(1 << i for i in range(7))
# Representatives named by (graph, first and second binary labels).
H1 = (104020, 4, 80)
H2 = (104020, 20, 68)
H3 = (104020, 20, 69)
H4 = (104020, 20, 71)
H5 = (104020, 20, 74)
H6 = (104096, 1, 104)
TARGETS = (H1, H2, H3, H4, H5, H6)


def parity(a):
    return a.bit_count() % 2


def anti(i, j):
    return parity(((i >> 2) & j & 3) ^ ((j >> 2) & i & 3))


def trans(i):
    return parity((i >> 2) & i)


EVEN = tuple(i for i in range(16) if not trans(i))
LINES = tuple((i, j, i ^ j) for i, j in combinations(range(1, 16), 2)
              if j < i ^ j and not anti(i, j))
check(len(LINES) == 15 and len(EVEN) == 10, 'small Pauli geometry')


@lru_cache(None)
def axes(t):
    """The six axes reversed by P_t times complex conjugation."""
    U = [x for x in range(1, 16) if trans(x) ^ anti(t, x)]
    a = U[0]
    A = tuple(x for x in U if x == a or anti(a, x))
    B = tuple(x for x in U if x not in A)
    for group in (A, B):
        check(len(group) == 3 and group[2] == group[0] ^ group[1]
              and anti(group[0], group[1]), 'qubit axes')
    check(all(not anti(x, y) for x in A for y in B), 'commuting qubits')
    check({t ^ x ^ y for x in A for y in B} == set(EVEN)-{t}, 'other quadrics')
    return A, B


def reduced(Q):
    row = [(m, v) for m, v in sorted(Q.items()) if v]
    if not row:
        return ()
    g = gcd(*(v for m, v in row))
    if row[0][1] < 0:
        g = -g
    return tuple((m, v//g) for m, v in row)


def quad(t):
    C = Counter()
    for u in range(4):
        C[tuple(sorted((u, u ^ (t & 3))))] += (-1)**parity((t >> 2) & u)
    return reduced(C)


def times(S, T):
    C = Counter()
    for m, c in S:
        for n, d in T:
            C[tuple(sorted(m+n))] += c*d
    return reduced(C)


def determinant(P):
    C = Counter()
    for r in permutations(range(4)):
        a = sum(i > j for i, j in combinations(r, 2))
        x = tuple((u ^ p) & 3 for u, p in zip(r, P))
        a += sum(parity((p >> 2) & i) for p, i in zip(P, x))
        C[tuple(sorted(x))] += (-1)**a
    return reduced(C)


def catalogue():
    tags = {}
    products = {times(quad(s), quad(t)): (s, t) for s in EVEN for t in EVEN if s <= t}
    check(len(products) == 55, 'symmetric quadratic products')
    counts = Counter()
    for U in combinations(range(16), 4):
        h = determinant(U)
        if not h:
            counts['zero'] += 1
        elif h in products:
            counts['product'] += 1
            tags[U] = ('product', products[h])
        else:
            A = tuple(sorted(x ^ U[0] for x in U[1:]))
            check(A in LINES, 'affine plane')
            tags[U] = ('plane', A)
            counts['plane'] += 1
    check(counts == {'zero': 240, 'product': 1520, 'plane': 60}, 'quartic counts')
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
        if k == 'product':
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
    A = [0]*7
    for i, j in combinations(range(7), 2):
        if (g >> (j*(j-1)//2+i)) & 1:
            A[i] |= 1 << j
            A[j] |= 1 << i
    return [sum(1 << j for j, a in enumerate(A) if parity(a & x)) for x in range(128)]


@lru_cache(None)
def errors(g):
    A = graph(g)
    return sorted(((x | z).bit_count(), A[x] ^ z, x)
                  for x in range(128) for z in range(128) if (x | z).bit_count() <= 2)


@lru_cache(None)
def compatible(g):
    """Check spaces of graph stabilizers diagonal in fixed product axes."""
    T = graph(g)
    seen = set()
    for x in range(128):
        for z in range(128):
            if x | z == 127:
                V = tuple(i for i, k in enumerate(T) if i & z == k & x)
                if len(V) >= 8:
                    seen.add(V)
    return tuple(seen)


def diagonal(g, a, b):
    return any(sum(not parity(i & a) and not parity(i & b) for i in V) >= 8
               for V in compatible(g))


def space(g, a, b):
    return [(i, y) for i, y in enumerate(graph(g))
            if not parity(i & a) and not parity(i & b)]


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
        k = h+4*parity(a & t)+8*parity(b & t)
        X[f].add(k)
        if not f and w == 1:
            single.add(k)
    check(len(X) == 32 and len(errors(g)) == 211 and 0 not in single, 'low images')
    s, i = offsets[127 ^ graph(g)[127]]
    return X, single, (s, i+4*parity(a)+8*parity(b))


def types(Z, single):
    # Any logical Pauli with nonzero expectation belongs to a whole
    # commuting triple of nonzero expectations, by purity of the vector.
    J = set().union(*(v for v in LINES if not Z.intersection(v)))
    if any(not any(anti(k, v) for v in J) for k in range(1, 16)):
        return
    if any(anti(v, w) for v, w in combinations(single, 2)):
        return
    yield -1
    if single:
        return  # use a rotation first, as proved in the text
    for t in EVEN:
        A, B = axes(t)
        if any(all(i ^ j not in Z for i in (0,)+A for j in (0,)+B
                   if i != j and i != x and j != y)
               for x in A for y in B):
            yield t


def survivors(key, spin=False):
    H = space(*key)
    X, single, (f, j) = blocks(*key)
    low = X[0].copy()
    if spin:
        # Only used on H6. Vanishing on one triple implies maximal
        # entanglement of the two virtual qubits.
        t = 12
        check(set(axes(t)[0]) <= low, 'maximal entanglement')
        X[f].add(j ^ t)
    left = []
    for t in types(low, single):
        if full(low-{0}, t, low):
            continue
        U = [i for i, B in X.items() if not full(B, t, low)]
        if any(all(not parity(i & h) for i in U) for h, z in H if h):
            continue
        if any(all(parity(i & h) for i in U) for h, z in H if (h | z).bit_count() == 3):
            continue
        left.append(t)
    return left


def restrictions(key):
    """At a fixed check basis, record the unordered local binary column spaces."""
    base, span = [], {0}
    for x, y in space(*key):
        if x not in span:
            base.append((x, y))
            span.update([u ^ x for u in span])
    check(len(base) == 5, 'check basis')
    T = []
    for b in BITS:
        p = sum(1 << i for i, (x, y) in enumerate(base) if x & b)
        q = sum(1 << i for i, (x, y) in enumerate(base) if y & b)
        T.append(tuple(sorted({0, p, q, p ^ q})))
    return T


def maps_to(A, B):
    """Only success is used. Check the 32-point linear map at each success."""
    counts = Counter(x for v in A for x in v)
    ref = Counter(x for v in B for x in v)
    if sorted(counts.values()) != sorted(ref.values()):
        return False
    def step(indices, targets, H):
        if not indices:
            check(len(H) == len(set(H.values())) == 32 and
                  all(H[x ^ y] == H[x] ^ H[y] for x, y in product(range(32), repeat=2)),
                  'binary isomorphism')
            check(sorted(tuple(sorted(map(H.get, v))) for v in A) == sorted(B),
                  'seven column images')
            return True
        i = max(indices, key=lambda j: (sum(t in H for t in A[j]), len(A[j])))
        for j in targets:
            if len(A[i]) != len(B[j]):
                continue
            for p in permutations(B[j][1:]):
                L = H.copy()
                for a, b in zip(A[i][1:], p):
                    if counts[a] != ref[b]:
                        break
                    if a in L:
                        if L[a] != b:
                            break
                    elif b in L.values():
                        break
                    else:
                        L.update({x ^ a: y ^ b for x, y in list(L.items())})
                else:
                    if step(indices-{i}, targets-{j}, L):
                        return True
        return False
    return step(set(range(7)), set(range(7)), {0: 0})


def exceptions():
    check(len(determinants()) == 1580, 'determinants')
    for t in EVEN:
        axes(t)
    reps = [restrictions(key) for key in TARGETS]
    result = []
    for g in ROOTS:
        count = [0]*8
        for a in range(1, 128):
            for b in range(a+1, 128):
                if b > a ^ b:
                    continue
                key = g, a, b
                if diagonal(*key):
                    count[0] += 1
                elif not survivors(key):
                    count[1] += 1
                else:
                    A = restrictions(key)
                    k = next((i for i, B in enumerate(reps) if maps_to(A, B)), None)
                    check(k is not None, ('uncovered', key))
                    count[2+k] += 1
        check(sum(count) == 2667, 'binary planes')
        print('Graph', g, count, flush=True)
        result.append(count)
    records = [survivors(k, k == H6) for k in TARGETS]
    print('Exceptional cases', records)
    check(records == [[-1], [8, 9], [6], [1], [15], []], 'remaining types')
    B, P, _ = blocks(*H1)
    check(1 in P and {1, 2, 3} <= B[0], 'physical rotation')
    return result


if __name__ == '__main__':
    exceptions()
