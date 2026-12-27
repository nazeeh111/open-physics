"""Exclude eighteen nonzero amplitudes. Unequal four-term sums and
the remaining transitions are treated before the companion equations."""
from pathlib import Path
from itertools import combinations, product, permutations
import argparse
from collections import Counter, defaultdict
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from subprocess import run
import json
import os
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from charts import BITS, PAIRS, check, masses, dot, diagonalize
from rows import System, normal, clean, echelon
from split import Proof

DATA = json.loads((HERE/'eighteen.json').read_bytes())
SETS = [tuple(v) for v in DATA['sets']]
TABLE = {(j, h, k): (p, m, X) for j, h, k, p, m, X in DATA['charts']}


def validate():
    check(len(SETS) == 7 and len(TABLE) == len(DATA['charts']) == 22, 'case data')
    for i, S in enumerate(SETS):
        check(len(S) == 18 and S == tuple(sorted(set(S))) and 0 <= S[0] <= S[-1] < 128,
              'support format')


def groups(S):
    T = defaultdict(list)
    for i, j in combinations(range(18), 2):
        h = S[i] ^ S[j]
        check(h.bit_count() >= 2, 'one-bit difference')
        if h.bit_count() > 2:
            continue
        if (S[i] & h) > (S[j] & h):
            i, j = j, i
        T[h, S[i] & h].append((i, j))
    return T


def conditions(S, level):
    def eq(x, y):
        a, b = x
        c, d = y
        return tuple(int(i == a)-int(i == b)-int(i == c)+int(i == d)
                     for i in range(18))+(1,)
    alternatives = []
    for V in groups(S).values():
        if len(V) == 2:
            alternatives.append([(eq(*V),)])
        elif len(V) == 4:
            sizes = defaultdict(list)
            for i, j in V:
                sizes[tuple(sorted((level[i], level[j])))].append((i, j))
            check(sorted(map(len, sizes.values())) == [2, 2], 'magnitude groups')
            (a, b), (c, d) = sizes.values()
            direct = eq(a, b), eq(c, d)
            same = tuple(x+y for x, y in zip(eq(a, c)[:-1], eq(b, d)[:-1]))+(0,)
            alternatives.append([direct, (same,)])
        else:
            check(len(V) == 5, 'transition size')
    for v in product(*alternatives):
        yield [t for choice in v for t in choice]


def chart(S, i, level, view):
    p, m, X = view
    check(len(X) == 18 and all(len(t) == 1+p+m and abs(t[0]) == 1 and
                               all(type(b) is int for b in t) for t in X), 'phase data')
    ex = [tuple(v[1+p:]) for v in X]
    keys = [(0,)*m]+[tuple(int(a == b) for b in range(m)) for a in range(m)]
    check(set(ex) == set(keys), 'amplitude labels')
    check(all(level[r] == level[s] for r, s in combinations(range(18), 2)
              if ex[r] == ex[s]), 'amplitude equality')
    L = [level[ex.index(t)] for t in keys]
    if i == 0:
        check(p == 0 and m == 4 and all(x+y == z for x, y, z in zip(L[0], L[2], L[4])),
              'strict order of magnitudes')
    else:
        check(m == 1 and all(2*x == y for x, y in zip(L[0], L[1])), 'ratio')
    G = [[1]*18]+[[int(bool(s & b)) for s in S] for b in BITS]
    G += list(zip(*(x[1:1+p] for x in X)))
    Q, h, _ = diagonalize(G, [0]*len(G), 18)
    return [(q, sum((v[0] < 0)*a for v, a in zip(X, q)) % 2) for q in Q[len(h):]]


def cover(i, S):
    U = masses(S)
    check(U, 'diagonal kernel')
    L = list(zip(*U))
    options = [chart(S, i, L, view) for (j, _, _), view in TABLE.items() if j == i]
    visited = set()
    n = k = 0
    for v in conditions(S, L):
        n += 1
        H = normal(v)
        if H is None or H in visited:
            continue
        visited.add(H)
        V, diag, rhs = diagonalize([a[:-1] for _, a in H], [a[-1] for _, a in H], 18)
        r = len(diag)
        if any(a % 2 for a in rhs[r:]):
            continue
        for u in product(*(range(d) for d in diag)):
            c = [F(x+2*y, d) for x, y, d in zip(rhs, u, diag)]
            b = [sum(x*y for x, y in zip(w, c)) for w in zip(*V)]
            check(any(all((dot(q, b)-s) % 2 == 0 and all(dot(q, w) == 0 for w in V[r:])
                          for q, s in Q) for Q in options), ('uncovered component', i))
            k += 1
    return n, k


def products(A):
    out = {}
    for key, L in groups(A.S).items():
        P = Counter()
        for i, j in L:
            u, c = A.X[A.S[i]]
            v, d = A.X[A.S[j]]
            w, b = A.add(u, A.conjugate(v))
            if A.m == 1:
                check(w[-1] >= 0, 'power of square root')
                b *= 2**(w[-1]//2)
                w = w[:-1]+(w[-1] % 2,)
            P[w] += c*d*b
        if clean(P):
            out[key] = clean(P)
    return out


def necessary(key, A):
    """Return signed monomial relations or None for a contradiction."""
    i, h, k = key
    T = products(A)
    if i == 0:
        P = T[3, 0]
        check(len(P) == 2 and {abs(x) for x in P.values()} == {2} and
              set(P) == {(1, 0, 0, 0), (1, 0, 0, 1)}, 'first list')
        return None
    if any(len(P) == 1 for P in T.values()):
        return None
    # Shifting the exponent lists can align two products. A one-term
    # consequence is impossible because all variables are nonzero.
    def translate(P):
        m = list(map(min, zip(*P)))
        return {tuple(x-y for x, y in zip(k, m)): v for k, v in P.items()}
    if any(len(row) == 1 for row in echelon([translate(P) for P in T.values()]).values()):
        return None
    H = []
    for P in T.values():
        if len(P) == 3 and {t[-1] for t in P} == {0} and sorted(map(abs, P.values())) == [1, 1, 2]:
            m = max(P, key=lambda t: abs(P[t]))
            for t in P:
                if t != m:
                    H.append(tuple(x-y for x, y in zip(t, m))+(int(P[t]*P[m] > 0),))
        if not h:
            continue
        # If P = R + sqrt(2) S vanishes then R^2-2 S^2 does as well.
        R = Counter()
        for a, c in P.items():
            for b, d in P.items():
                if a[-1] == b[-1]:
                    w = tuple(x+y for x, y in zip(a[:-1], b[:-1]))+(0,)
                    R[w] += c*d*(1 if not a[-1] else -2)
        Q = clean(R)
        if len(Q) == 1:
            return None
        if len(Q) == 2:
            a, b = Q
            check(abs(Q[a]) == abs(Q[b]), 'binomial lengths')
            H.append(tuple(x-y for x, y in zip(a, b))+(int(Q[a]*Q[b] > 0),))
    return normal(H)


def terminal(*args):
    raise ArithmeticError('unresolved companion system')


def test():
    validate()
    vals = [cover(i, S) for i, S in enumerate(SETS)]
    print('Eighteen phase cover', vals, flush=True)
    counts = Counter()
    for key, v in TABLE.items():
        i, h, k = key
        S = SETS[i]
        A = System(S, v)
        H = necessary(key, A)
        if H is None:
            counts['transition'] += 1
            print('Transition', key, flush=True)
            continue
        B = Proof('size eighteen', 0, S, v, terminal)
        B.visit(H, *A.root(), ())
        print('Companions', key, H, dict(B.count), flush=True)
        counts['plane'] += 1
    check(counts == {'transition': 13, 'plane': 9}, 'last chart counts')
    print('Eighteen chart totals', dict(counts), flush=True)


def image(S, target):
    # Match a distinguished row, then try every weight-compatible
    # permutation of columns on the two translated lists.
    T = sorted(t ^ target[0] for t in target)
    pattern = sorted(t.bit_count() for t in T)
    w = [sum(bool(t & b) for t in T) for b in BITS]
    for x in S:
        L = [x ^ y for y in S]
        if sorted(t.bit_count() for t in L) != pattern:
            continue
        old = {b: sum(bool(t & b) for t in L) for b in BITS}
        for perm in permutations(BITS):
            if any(old[b] != v for b, v in zip(perm, w)):
                continue
            if sorted(sum(1 << i for i, b in enumerate(perm) if v & b) for v in L) == T:
                return True
    return False


def check_records(records):
    validate()
    hits = Counter()
    for s in records:
        check(len(set(s)) == len(s) == 18 and 0 <= min(s) <= max(s) < 128, 'input')
        i = next((j for j, T in enumerate(SETS) if image(s, T)), None)
        check(i is not None, 'orbit')
        hits[i] += 1
    check(hits == Counter(range(7)), 'expected one ordered representative per list')
    print('Covered by the seven lists', dict(sorted(hits.items())), flush=True)


def arrays():
    with TemporaryDirectory() as temp:
        binary = Path(temp)/'arrays18'
        run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv',
             HERE/'arrays18.cpp', '-o', binary], check=True)
        s = run([binary, '18'], capture_output=True, text=True, check=True)
        nums = s.stderr.split()
        rows = [tuple(map(int, r.split())) for r in s.stdout.splitlines()]
        check(len(rows) == int(nums[-1]) and int(nums[10]) == 134, 'enumeration counts')
        print('Ordered search', s.stderr.strip(), flush=True)
        check_records(rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage', choices=('arrays', 'phases', 'all'), default='all')
    mode = parser.parse_args().stage
    if mode != 'phases':
        arrays()
    if mode != 'arrays':
        test()
    print('Size eighteen verified for', mode)
