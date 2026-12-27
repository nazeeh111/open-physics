"""An independent test of the two-phase families after physical.cpp.

A row is a dictionary keyed by (coordinate, degree in a, degree in b).
Scalars use coordinate zero. Matrices are eliminated before taking
exterior products. The triangular pair identities are used directly.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
from subprocess import run
import os
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EXPECTED = [(104020, 4, 80, 8), (104020, 20, 68, 8), (104020, 20, 68, 9),
            (104020, 20, 69, 6), (104020, 20, 71, 1), (104020, 20, 74, 15)]
ONE = {(0, 0, 0): 1}


def demand(b, msg):
    if not b:
        raise ArithmeticError(msg)


def tables(s):
    stream = iter(s.splitlines())
    for e in EXPECTED:
        flag, *label = next(stream).split()
        demand(flag == 'space' and tuple(map(int, label)) == e, 'physical labels')
        head, u, v, _ = map(int, next(stream).split())
        demand(head == -1 and (u & v).bit_count() % 2 == 1, 'spin')
        blocks = defaultdict(list)
        for _ in range(211):
            h, f, t, c = map(int, next(stream).split())
            demand(0 <= h < 128 and h.bit_count() <= 2 and 0 <= f < 128
                   and 0 <= t < 128 and c in (-1, 1), 'action')
            blocks[h].append((f, t, c))
        demand(len(blocks) == 29 and all(len(B) == 3**h.bit_count() for h, B in blocks.items()),
               'error counts')
        yield e, u, v, blocks
    demand(next(stream, None) is None, 'extra labels')


def nonzero(R):
    return {j: c for j, c in R.items() if c}


def reduced(A):
    R = nonzero(A)
    if not R:
        return R
    g = gcd(*R.values())
    if R[max(R)] < 0:
        g = -g
    x = min(i for k, i, j in R)
    y = min(j for k, i, j in R)
    return {(k, i-x, j-y): c//g for (k, i, j), c in R.items()}


def subtract(A, B):
    R = A.copy()
    for j, c in B.items():
        R[j] = R.get(j, 0)-c
    return nonzero(R)


def multiply(P, A):
    R = defaultdict(int)
    for (tag, i, j), s in P.items():
        demand(tag == 0, 'scalar')
        for (l, x, y), t in A.items():
            R[l, x+i, y+j] += s*t
    return nonzero(R)


def attempt(row, a, b, c):
    # Divide from the high end, without allowing negative exponents.
    m, h = row.copy(), {}
    while m:
        l, x, y = max(m)
        z = m.pop((l, x, y))
        if not z:
            continue
        if x < a or y < b:
            return None
        k = l, x-a, y-b
        h[k] = z
        m[k] = m.get(k, 0)-z*c
    demand(multiply({(0, a, b): 1, (0, 0, 0): c}, h) == row, 'binomial factor')
    return h


def remove(row):
    z = reduced(row)
    for i, j in ((1, 0), (0, 1), (0, 2), (2, 0)):
        for c in (1, -1):
            while len(z) > 1 and (w := attempt(z, i, j, c)) is not None:
                z = w
    return z


def coeff(A, index):
    return {(0, i, j): c for (k, i, j), c in A.items() if k == index}


def system(M, base):
    """Simultaneous row reduction in one target fibre."""
    P = {}
    free = set(range(base, base+4))
    M = [remove(v) for v in M]
    def clear(B):
        h = coeff(B, i)
        if not h:
            return B
        return remove(subtract(multiply(d, B), multiply(h, row)))
    while True:
        choice = None
        for i in sorted(free, reverse=True):
            for j, row in enumerate(M):
                d = coeff(row, i)
                if d and len(remove(d)) == 1:
                    cost = (len(d), len(row), -i, j)
                    if choice is None or cost < choice:
                        choice = cost
        if choice is None:
            break
        _, _, p, j = choice
        i = -p
        row = M.pop(j)
        d = coeff(row, i)
        P = {a: clear(b) for a, b in P.items()}
        M = [m for v in M if (m := clear(v))]
        P[i] = row
        free.remove(i)
    # Clear denominators. Each free parameter has a separate column.
    Z = defaultdict(dict)
    for a in free:
        A = {a: ONE}
        for i, U in P.items():
            d = coeff(U, i)
            demand(len(remove(d)) == 1, 'pivot coefficient')
            A = {s: multiply(d, V) for s, V in A.items()}
            A[i] = subtract({}, multiply(coeff(U, a), ONE))
            for h in P:
                if h == i:
                    break
                A[i] = multiply(coeff(P[h], h), A[i])
        B = remove({(s, x, y): w for s, V in A.items() for (_, x, y), w in V.items()})
        demand(len(remove(coeff(B, a))) == 1, 'free coordinate')
        for (s, x, y), w in B.items():
            Z[s][a, x, y] = w
    return Z


def apply(row, Y):
    B = Counter()
    for (s, a, b), c in row.items():
        for (u, i, j), d in Y.get(s, {}).items():
            B[u, a+i, b+j] += c*d
    return remove(B)


def one_word(u, v, ops):
    A = defaultdict(list)
    # x=(1,a,b,ab), so conjugating inverts its two phases.
    for B in ops.values():
        for f, t, c in B:
            row = {(s ^ f, -(s & 1), -(s >> 1)): (-1)**((s ^ f) & t).bit_count()
                   for s in range(4)}
            A[f & 124].append(row)
    A[u & 124].append({(s ^ u, s & 1, s >> 1): (-1)**((s ^ u) & v).bit_count()
                        for s in range(4)})
    Z = {}
    residual = []
    for base in range(0, 128, 4):
        T = system(A[base], base)
        for row in A[base]:
            R = apply(row, T)
            if R:
                residual.append(R)
        Z.update(T)
    while True:
        gone = {next(iter(r))[0] for r in residual if len(r) == 1}
        if not gone:
            break
        def retain(row):
            return {h: x for h, x in row.items() if h[0] not in gone}
        residual = [s for r in residual if (s := remove(retain(r)))]
        Z = {i: T for i, r in Z.items() if (T := retain(r))}
    free = sorted({i for row in Z.values() for i, x, y in row})
    return Z, free, residual


def equations(u, v, ops, Z, free, residual):
    """Expand the ordinary three-row determinant against signed permutations."""
    def add(C, a, b, x, y, c):
        if a < b:
            C[(a, b), x, y] += c
        if b < a:
            C[(b, a), x, y] -= c
    for i in free:
        for row in residual:
            M = Counter()
            for (j, a, b), d in row.items():
                add(M, i, j, a, b, d)
            if (r := remove(M)):
                yield r
    @lru_cache(None)
    def minor(i, j):
        M = Counter()
        for (p, a, b), c in Z.get(i, {}).items():
            for (q, d, e), f in Z.get(j, {}).items():
                add(M, p, q, a+d, b+e, c*f)
        return nonzero(M)
    S = Counter()
    for i in Z:
        for k, c in minor(i ^ u, i).items():
            S[k] += (-1)**(v & i).bit_count()*c
    if (s := remove(S)):
        yield s
    def det(M, i, j, k, d):
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            if a < 4 and b in Z and c in Z:
                for (p, h, l), f in minor(b, c).items():
                    M[p, h+(a & 1), l+(a >> 1)] += d*f
    edges = list(combinations(range(7), 2))
    W = defaultdict(Counter)
    # Columns of the error map and of the spin product are signed
    # coordinate vectors. Antisymmetry accounts for one common factor.
    for e in edges:
        for f, t, c in ops[(1 << e[0]) | (1 << e[1])]:
            shifts = [(s ^ f, (-1)**(t & s).bit_count()) for s in range(128)]
            B = [(j ^ u, i, d*(-1)**(j & v).bit_count())
                 for i, (j, d) in enumerate(shifts)
                 if (j ^ u) < i and (j ^ u < 4 or (j ^ u) in Z) and (i < 4 or i in Z)]
            for i, (o, h) in enumerate(shifts):
                if i >= 4 and i not in Z:
                    continue
                for j, k, sign in B:
                    det(W[o, e], i, j, k, c*h*sign)
    for o in range(128):
        T = W[o, (0, 1)].copy()
        T.update(W[o, (0, 2)])
        T.subtract(W[o, (1, 2)])
        total = Counter({k: -5*c for k, c in T.items()})
        for j in range(1, 7):
            total.update({k: 2*c for k, c in W[o, (0, j)].items()})
        if (s := remove(total)):
            yield s
        for i, j in combinations(range(1, 7), 2):
            U = T.copy()
            U.update(W[o, (i, j)])
            U.subtract(W[o, (0, i)])
            U.subtract(W[o, (0, j)])
            if (s := remove(U)):
                yield s


def span(L):
    """Back substitution in degree order. Only integral multiples are used."""
    def key(k):
        p, i, j = k
        return (i+j, j, i, p)
    def elim(r, p, col):
        a, b = p[col], r[col]
        d = gcd(a, b)
        T = subtract({j: (a//d)*c for j, c in r.items()},
                     {j: (b//d)*c for j, c in p.items()})
        g = gcd(*T.values())
        return T if g <= 1 else {k: q//g for k, q in T.items()}
    P = {}
    for row in L:
        while row:
            col = max(row, key=key)
            if col not in P:
                P[col] = row
                break
            row = elim(row, P[col], col)
    for j in sorted(P, key=key):
        A = P[j]
        for k in A.keys() & P.keys()-{j}:
            if k in A:
                A = elim(A, P[k], k)
        P[j] = A
    return P.values()


def unique(L):
    return [dict(r) for r in sorted(set(tuple(sorted(t.items())) for t in L if t))]


def finish(pairs, eq):
    need = set(pairs)
    T = unique(eq)
    for d in (0, 0, 0, 1, 1, 2, 0, 0, None):
        while True:
            singles = {next(iter(v))[0] for v in T if len(v) == 1}
            if not singles:
                break
            need -= singles
            T = unique(remove({k: c for k, c in r.items() if k[0] in need}) for r in T)
        if d is None:
            break
        if not need:
            return
        V = [{(p, i+x, j+y): c for (p, i, j), c in r.items()}
             for r in T for x, y in product(range(d+1), repeat=2)]
        T = unique(remove(r) for r in span(V))
    demand(not need, ('possible minors', need))


def audit(e, u, v, ops):
    Z, D, residual = one_word(u, v, ops)
    T = defaultdict(list)
    for A in equations(u, v, ops, Z, D, residual):
        g, = {(i ^ j) >> 2 for (i, j), a, b in A}
        T[g].append(A)
    pairs = defaultdict(list)
    for i, j in combinations(D, 2):
        pairs[(i ^ j) >> 2].append((i, j))
    for g, U in pairs.items():
        finish(U, T[g])
    print('Exterior audit', e, len(D), sum(map(len, pairs.values())), flush=True)


def main():
    with TemporaryDirectory() as folder:
        def build(name):
            p = Path(folder)/name
            run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv',
                 HERE/(name+'.cpp'), '-o', p], check=True)
            return p
        run([build('planes')], check=True)
        z = run([build('physical')], check=True, capture_output=True, text=True)
        for entry in tables(z.stdout):
            audit(*entry)
    print('Five-check audit passed.')


if __name__ == '__main__':
    main()
