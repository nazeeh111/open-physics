"""Cover the possible phases by real tori, using integral row and column operations."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
BITS = tuple(1 << j for j in range(7))
PAIRS = tuple(a + b for a, b in combinations(BITS, 2))


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def read_cases():
    d = json.loads((HERE/'cases.json').read_bytes())
    sets = [tuple(t) for t in d['sets']]
    charts = {(j, k): (p, m, X) for j, k, p, m, X in d['charts']}
    check(len(sets) == len(set(sets)) == 31, 'representatives')
    check(len(charts) == len(d['charts']) == 38, 'chart count')
    for S in sets:
        check(len(S) == 16 and sorted(set(S)) == list(S) and
              S[0] == 0 and S[-1] < 128, 'support format')
    return sets, charts


def diagonalize(rows, rhs, n):
    """Transform L theta = d modulo two. The column changes act on theta."""
    v = [[int(i == j) for j in range(n)] for i in range(n)]
    a, d = list(map(list, rows)), list(rhs)
    check(len(a) == len(d) and all(len(row) == n for row in a), 'matrix shape')
    r = 0
    while r < min(n, len(a)):
        pivot = min(((abs(a[i][j]), i, j) for i in range(r, len(a))
                     for j in range(r, n) if a[i][j]), default=None)
        if pivot is None:
            break
        _, i, j = pivot
        a[i], a[r] = a[r], a[i]
        d[i], d[r] = d[r], d[i]
        for row in a+v:
            row[r], row[j] = row[j], row[r]
        if a[r][r] < 0:
            a[r] = [-u for u in a[r]]
            d[r] = -d[r]
        h = a[r][r]
        for i in range(r+1, len(a)):
            q = a[i][r]//h
            if q:
                a[i] = [x-q*y for x, y in zip(a[i], a[r])]
                d[i] -= q*d[r]
        for j in range(r+1, n):
            q = a[r][j]//h
            if q:
                for row in a+v:
                    row[j] -= q*row[r]
        if all(not row[r] for row in a[r+1:]) and not any(a[r][r+1:]):
            r += 1
    check(all(not a[i][j] for i in range(len(a))
              for j in range(n) if i != j), 'diagonalization')
    return tuple(zip(*v)), [a[i][i] for i in range(r)], d


def components(equations, n=16):
    V, h, d = diagonalize(equations, [1]*len(equations), n)
    r = len(h)
    if any(t % 2 for t in d[r:]):
        return
    for z in product(*(range(k) for k in h)):
        c = [F(x+2*j, k) for x, j, k in zip(d, z, h)]
        b = tuple(sum(u*v for u, v in zip(c, row)) % 2 for row in zip(*V)) if c else (0,)*n
        check(all(dot(e, b) % 2 == 1 for e in equations), 'translate')
        check(all(not dot(e, w) for e in equations for w in V[r:]), 'kernel')
        yield b, V[r:]


def sign(x):
    return 1-2*(x.bit_count() % 2)


def masses(S):
    # Rows are evaluated on the 16 physical strings. Return columns
    # of a real basis for the possible arrays of squared moduli.
    equations = [[sign(s & b) for s in S] for b in BITS+PAIRS]
    V, h, _ = diagonalize(equations, [0]*len(equations), len(S))
    return V[len(h):]


def patterns(S, level):
    """A flip at a marked pair must have a cancelling list of products."""
    idx = {s: i for i, s in enumerate(S)}
    all_choices = []
    for mask in PAIRS:
        for b in (0, mask & -mask):
            edges = [(i, idx[s ^ mask]) for i, s in enumerate(S)
                     if s & mask == b and s ^ mask in idx]
            if not edges:
                continue
            def relation(l, k):
                i, j = edges[l]
                u, v = edges[k]
                return tuple((t == i)-(t == j)-(t == u)+(t == v)
                             for t in range(16))
            if len(edges) == 2:
                all_choices.append([(relation(0, 1),)])
            else:
                check(len(edges) == 4, 'unexpected transition')
                sizes = {tuple(sorted((level[i], level[j]))) for i, j in edges}
                check(len(sizes) == 1, 'unequal products')
                options = []
                for j in range(1, 4):
                    u, v = [i for i in range(1, 4) if i != j]
                    options.append((relation(0, j), relation(u, v)))
                all_choices.append(options)
    for P in product(*all_choices):
        yield tuple(t for pair in P for t in pair)


def actions(S):
    # Only isometries of the cube that carry this support onto itself.
    idx = {s: i for i, s in enumerate(S)}
    yield tuple(range(16))
    for p in permutations(BITS):
        images = [sum(z for b, z in zip(BITS, p) if s & b) for s in S]
        for t in S:
            if all(x ^ t in idx for x in images):
                yield tuple(idx[x ^ t] for x in images)


def chart_rows(S, table, level, special):
    for p, m, X in table:
        check(len(X) == 16 and p >= 0 and m >= 0, 'chart size')
        check(all(len(x) == p+m+1 and abs(x[0]) == 1 and
                  all(type(q) is int for q in x) for x in X), 'chart entries')
        tags = [tuple(x[1+p:]) for x in X]
        valid = [(0,)*m] + [tuple(int(i == j) for j in range(m)) for i in range(m)]
        check(set(tags) == set(valid), 'modulus tags')
        check(all(level[i] == level[j] for i in range(16) for j in range(i)
                  if tags[i] == tags[j]), 'modulus match')
        if special:
            check(m == 2, 'modulus count')
            r, s, t = [tags.index(l) for l in valid]
            check(all(u[t] == u[r]+u[s] for u in zip(*level)),
                  'special quadratic relation')
        c = tuple(int(x[0] < 0) for x in X)
        L = [[1]*16] + [[int(bool(s & b)) for s in S] for b in BITS]
        L.extend(list(w) for w in zip(*(a[1:1+p] for a in X)))
        V, h, _ = diagonalize(L, [0]*len(L), 16)
        Q = V[len(h):]
        check(all(not dot(q, x) for x in L for q in Q), 'annihilators')
        yield c, Q, tags


def covered(item, tests):
    c, free = item
    return any(all(not dot(q, w) for q, b in Q for w in free) and
               all((dot(q, c)-b) % 2 == 0 for q, b in Q) for Q in tests)


def edge(S):
    for a, b in combinations(S, 2):
        if (a ^ b).bit_count() == 1:
            keep = 127 ^ a ^ b
            if all((((s ^ a) & keep).bit_count() in (3, 4)) for s in S if s not in (a, b)):
                return a, b
    raise ArithmeticError(('no edge with the required distance set', S))


def covers(S, j, table):
    U = masses(S)
    if j <= 6:
        check(not table and edge(S) == (0, 1), 'one-bit choice')
        return 0, 0
    if j == 30:
        check(not table and all((a ^ b).bit_count() >= 3
              for a, b in combinations(S, 2)), 'separated')
        return 0, 0
    check(U and all((a ^ b).bit_count() != 1 for a, b in combinations(S, 2)),
          'scope of transition pass')
    level = list(zip(*U))
    variants = list(chart_rows(S, table, level, j == 7))
    tests, n, m, done = [], 0, 0, set()
    group = actions(S)
    def extend():
        try:
            perm = next(group)
        except StopIteration:
            return False
        for c, Q, tags in variants:
            check(all(level[perm[i]] == level[perm[k]] for i in range(16)
                      for k in range(i) if tags[i] == tags[k]), 'permuted levels')
            if j == 7:
                check(perm == tuple(range(16)), 'special coordinate labels')
            inv = [perm.index(u) for u in range(16)]
            tests.append(tuple((tuple(q[i] for i in inv), dot(q, c) % 2) for q in Q))
        return True
    extend()
    for A in ([()] if j == 7 else patterns(S, level)):
        n += 1
        for item in components(A):
            m += 1
            if item in done:
                continue
            if covered(item, tests):
                done.add(item)
                continue
            while True:
                old = len(tests)
                check(extend(), ('uncovered phase', j, A, item))
                if covered(item, tests[old:]):
                    break
            done.add(item)
    check(bool(variants) == bool(m), 'unused support')
    return n, m


def main():
    sets, charts = read_cases()
    total = [0, 0]
    for j, S in enumerate(sets):
        table = [v for (i, _), v in charts.items() if i == j]
        n, m = covers(S, j, table)
        print(j, n, m, len(table), flush=True)
        total[0] += n
        total[1] += m
    check(total == [963, 920], 'phase totals')
    print('Phase choices and consistent components', *total)


if __name__ == '__main__':
    main()
