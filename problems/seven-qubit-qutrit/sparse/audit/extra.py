"""Independent coverage and companion test on eighteen outcomes."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from tori import levels, require, annihilator, hermite
from linear import lattice, normal, Ring, rowbasis, tidy
from interpreter import Reader

D = json.loads((HERE.parent/'checks'/'eighteen.json').read_bytes())


def pairs(S):
    L = {x: i for i, x in enumerate(S)}
    for a in range(7):
        h = 1 << a
        require(all((x ^ h) not in L for x in S), 'one-bit distance')
        for b in range(a):
            m = h | (1 << b)
            for s in (0, 1 << b):
                U = [(i, L[x ^ m]) for i, x in enumerate(S) if x & m == s and x ^ m in L]
                if U:
                    yield U


def match(S, L):
    flags = []
    for U in pairs(S):
        def edge(u):
            return [int(v == u[0])-int(v == u[1]) for v in range(18)]
        def opposite(v, w):
            return tuple(a-b for a, b in zip(edge(v), edge(w)))+(1,)
        if len(U) == 2:
            flags.append([(opposite(*U),)])
        if len(U) == 4:
            labels = [frozenset((L[i], L[j])) for i, j in U]
            first, second = sorted(set(labels), key=lambda s: sorted(s))
            v, w = [u for u, key in zip(U, labels) if key == first]
            x, y = [u for u, key in zip(U, labels) if key == second]
            q = tuple(a+b-c-d for a, b, c, d in zip(edge(v), edge(w), edge(x), edge(y)))
            flags.append([(q+(0,),), (opposite(v, w), opposite(x, y))])
    for paths in product(*flags):
        yield [r for child in paths for r in child]


def forms(rows):
    H, rest = hermite(rows, 18)
    if any(t[-1] % 2 for t in rest):
        return None
    return tuple(t[:-1]+(t[-1] % 2,) for t in H)


def follows(H, t):
    for row in H:
        i = max(k for k, w in enumerate(row[:-1]) if w)
        a, r = divmod(t[i], row[i])
        if r:
            return False
        t = tuple(x-a*y for x, y in zip(t, row))
    return not any(t[:-1]) and t[-1] % 2 == 0


def halve(H):
    # Any even combination of independent rows permits a sign split.
    M = {}
    for r in H:
        while True:
            h = next((i for i, v in enumerate(r[:-1]) if v % 2), None)
            if h is None:
                y = tuple(t//2 for t in r[:-1])
                return [y+(r[-1]/Fraction(2)+s,) for s in (0, 1)]
            if h not in M:
                M[h] = r
                break
            r = tuple(a-b for a, b in zip(r, M[h]))
    return []


def describe(S, number, L, data):
    p, m, X = data
    require(len(X) == 18 and all(len(r) == 1+p+m and r[0] in (1, -1) and
            all(type(v) is int for v in r) for r in X), 'rows')
    E = {}
    for j, r in enumerate(X):
        y = r[p+1:]
        require(all(t in (0, 1) for t in y) and sum(y) <= 1, 'level')
        key = sum((i+1)*x for i, x in enumerate(y))
        E.setdefault(key, L[j])
        require(E[key] == L[j], 'same probability')
    if number == 0:
        require((p, m) == (0, 4) and all(x-y == z for x, y, z in zip(E[4], E[0], E[2])),
                'nonzero difference')
    else:
        require(m == 1 and tuple(2*v for v in E[0]) == E[1], 'square root')
    G = [(1,)+tuple(int(a) for a in format(x, '07b'))+tuple(row[1:p+1]) for x, row in zip(S, X)]
    return [q+(sum(v for v, r in zip(q, X) if r[0] < 0) % 2,) for q in annihilator(G)]


def phase():
    S = D['sets']
    require(len(S) == 7 and len(D['charts']) == 22, 'dimensions')
    counts = []
    for i, T in enumerate(S):
        require(sorted(set(T)) == T and len(T) == 18 and 0 <= min(T) <= max(T) < 128,
                'support data')
        L = levels(T)
        require(len(L) == 18, 'kernel')
        templates = [describe(T, i, L, w) for j, h, k, *w in D['charts'] if i == j]
        seen = set()
        def check(H):
            if H is None or H in seen:
                return
            if not any(all(follows(H, t) for t in B) for B in templates):
                children = halve(H)
                require(children, ('phase not covered', i))
                for c in children:
                    K = forms(H+(c,))
                    require(K != H, 'proper split')
                    check(K)
            seen.add(H)
        n = 0
        for W in match(T, L):
            check(forms(W))
            n += 1
        counts.append(n)
    require(counts == [8, 1, 4, 4, 16, 16, 1], 'matching coverage')
    print('Independent phase cover', counts, flush=True)


def infer(i, S, p, m, X):
    if i == 0:
        # The transition flipping the two low bits has two products
        # from each of two distinct lengths.
        z = Counter()
        for j, s in enumerate(S):
            if s % 4 or s+3 not in S:
                continue
            r, b = X[j], X[S.index(s+3)]
            z[tuple(a+b for a, b in zip(r[1:], b[1:]))] += r[0]*b[0]
        require(set(z) == {(1, 0, 0, 0), (1, 0, 0, 1)} and
                all(abs(t) == 2 for t in z.values()), 'two lengths')
        return None
    R = []
    tests = []
    for edges in pairs(S):
        P = Counter()
        for j, k in edges:
            a, b = X[j], X[k]
            w = tuple(v-t for v, t in zip(a[1:-1], b[1:-1]))
            exp = a[-1]+b[-1]
            P[w+(exp % 2,)] += a[0]*b[0]*(2 if exp == 2 else 1)
        if not tidy(P):
            continue
        Q = tidy(P)
        if len(Q) == 1:
            return None
        # Align a common term at the origin. Several distinct cancellations
        # can be needed in the same calculation.
        for v in Q:
            tests.append({tuple(a-b for a, b in zip(x, v)): t for x, t in Q.items()})
        if len({k[-1] for k in Q}) == 1:
            h = max(Q, key=lambda a: abs(Q[a]))
            if 2*abs(Q[h]) == sum(abs(c) for c in Q.values()):
                for it in Q:
                    if it != h:
                        R.append(tuple(a-b for a, b in zip(h, it))+(int(Q[it]*Q[h] > 0),))
        # For 2 w +/- sqrt(2) (u+v)=0 with uv=w^2 and all
        # u,v,w unit, the ratio u/w has fourth power -1.
        if sorted(map(abs, Q.values())) == [1, 1, 2]:
            h, = [u for u, c in Q.items() if abs(c) == 2]
            a, b = [t for t in Q if t != h]
            if h[-1] == 0 and a[-1] == b[-1] == 1 and Q[a] == Q[b] and all(
                    u+v == 2*t for u, v, t in zip(a[:-1], b[:-1], h[:-1])):
                R.append(tuple(4*(u-v) for u, v in zip(a[:-1], h[:-1]))+(0, 1))
    if any(len(row) == 1 for row in rowbasis(tests)):
        return None
    return lattice(tuple(R))


class Check(Reader):
    def __init__(self, key, coordinates, actions):
        self.j, self.k = key, 0
        self.ops = iter(actions)
        self.chart = coordinates
        self.count = Counter()

    def terminal(self, *args):
        raise ArithmeticError('unexpected terminal')


def companion():
    raw = json.loads((HERE/'steps.json').read_bytes())
    guide = {tuple(k): (rows, ops) for k, rows, ops in raw}
    require(len(guide) == len(raw) == 9, 'guide records')
    pre = 0
    for i, h, k, p, m, X in D['charts']:
        key = i, h, k
        S = D['sets'][i]
        L = infer(i, S, p, m, X)
        if L is None:
            require(key not in guide, 'unneeded tree')
            pre += 1
            continue
        rows, ops = guide.pop(key)
        require(all(len(r) == p+m+1 and not any(normal(L, tuple(r))) for r in rows),
                ('initial relations', key))
        H = lattice(tuple(map(tuple, rows)))
        chart = (p, m, {s: (tuple(v[1:]), v[0]) for s, v in zip(S, X)})
        # The initial monomial elimination is common to all branches
        # on this chart. Specialize only after that elimination, so that
        # the pivot positions still refer to the unspecialized equations.
        root = Ring(chart, ())
        M, Z, F = root.initial()
        while ops and ops[0][0] in ('p', 'r', 'a'):
            (cmd, *args), *ops = ops
            if cmd == 'p':
                M, Z, F = root.pivots(M, Z, F, args[0])
            elif cmd == 'r':
                M = rowbasis(M)
            else:
                M = sorted(rowbasis(M)+M, key=len)
        reader = Check(key, chart, ops)
        reader.walk(H, (M, Z, F), [])
        require(next(reader.ops, None) is None, 'trailing instruction')
        print('Independent companions', key, dict(reader.count), flush=True)
    require(pre == 13 and not guide, 'closure')
    print('Independent closure of all 22 families.')


def maps(S, T):
    # Construct a permutation one output bit at a time. Branches are
    # kept only if all prefix counts are exactly those of T.
    C = [Counter(t % (2**k) for t in T) for k in range(1, 8)]
    def step(data, remaining):
        if not remaining:
            return sorted(data) == T
        k = 7-len(remaining)
        for i in remaining:
            v = [int(bool(t & (1 << i))) for t in S]
            for flip in (0, 1):
                L = [a+((b ^ flip) << k) for a, b in zip(data, v)]
                if Counter(L) == C[k] and step(L, remaining-{i}):
                    return True
        return False
    return step([0]*18, set(range(7)))


def cover(records):
    ref = D['sets']
    def distances(S):
        return sorted((s ^ t).bit_count() for s, t in combinations(S, 2))
    stats = [0]*len(ref)
    signatures = list(map(distances, ref))
    for s in records:
        require(len(s) == len(set(s)) == 18 and 0 <= min(s) <= max(s) < 128, 'points')
        v = distances(s)
        j = next((i for i, L in enumerate(ref) if signatures[i] == v and maps(s, L)), None)
        require(j is not None, 'image')
        stats[j] += 1
    require(stats == [12, 2, 6, 12, 6, 6, 6], 'second orbit counts')
    print('Independent coverage', stats, flush=True)


def arrays():
    with TemporaryDirectory() as where:
        exe = Path(where)/'extension'
        run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv',
             '-DEIGHTEEN', HERE/'extend.cpp', '-o', exe], check=True)
        result = run([exe, '18', '-1'], text=True, capture_output=True, check=True)
        t = result.stderr.split()
        require(tuple(map(int, t[3:8]+t[13:17])) ==
                (232, 14123, 2203347, 21307219, 914704, 10356, 62588, 8465, 50),
                'second totals')
        records = [tuple(map(int, r.split())) for r in result.stdout.splitlines()]
        require(int(t[-1]) == len(records) == 50, 'records')
        print('Independent search', result.stderr.strip(), flush=True)
        cover(records)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage', choices=('arrays', 'phases', 'all'), default='all')
    mode = parser.parse_args().stage
    if mode != 'phases':
        arrays()
    if mode != 'arrays':
        phase()
        companion()
    print('Independent size eighteen checks passed for', mode)
