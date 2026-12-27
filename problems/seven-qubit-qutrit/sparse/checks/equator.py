"""The last five check spaces. Work over the two equatorial phase variables.
All equations are homogeneous in x. Both phases have fourth power different
from one. Only factors known to be nonzero are removed from a whole row.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import five
from five import check, parity

XY = [(0, 0), (1, 0), (0, 1), (1, 1)]


def sign(n):
    return 1-2*parity(n)


def sym(x, y):
    return parity((((x >> 7) & y) ^ ((y >> 7) & x)) & 127)


def weight(x):
    return ((x >> 7) | (x & 127)).bit_count()


def frame(key, t):
    """Choose seven commuting Z generators and dual commuting X generators."""
    g, a, b = key
    M, _, _ = five.blocks(*key)
    def lift(k):
        h = next(i for i in range(128) if parity(i & a)+2*parity(i & b) == k >> 2)
        return h | ((five.graph(g)[h] ^ (0, a, b, a ^ b)[k & 3]) << 7)
    X, Z = [], []
    for U in five.axes(t):
        p, = set(U) & M[0]
        Z.append(lift(p))
        X.append(lift(next(q for q in U if q != p)))
    span = {0}
    for i, d in five.space(*key):
        if i not in span:
            Z.append(i | (d << 7))
            span.update([x ^ i for x in span])
    check(len(Z) == 7, 'commuting generators')
    for k in range(2, 7):
        v = next(w for w in range(1 << 14) if
                 all(sym(w, z) == int(k == i) for i, z in enumerate(Z)))
        for j, x in enumerate(X):
            if sym(v, x):
                v ^= Z[j]
        X.append(v)
    check(all(not sym(u, v) for A in (X, Z) for u in A for v in A), 'isotropy')
    check(all(sym(x, z) == int(i == j) for i, x in enumerate(X)
              for j, z in enumerate(Z)), 'dual frame')
    return X, Z


def operators(X, Z):
    def spin(A):
        return sum((weight(v) % 2) << i for i, v in enumerate(A))
    u, z = spin(Z), spin(X)
    check(parity(u & z), 'skew spin')
    W = defaultdict(list)
    for w in range(1 << 14):
        if weight(w) > 2:
            continue
        f, t = [sum(sym(w, v) << j for j, v in enumerate(A)) for A in (Z, X)]
        check(parity((u & t) ^ (z & f) ^ (f & t)) == weight(w) % 2, 'spin sign')
        W[(w >> 7) | (w & 127)].append((f, t))
    check(sum(map(len, W.values())) == 211, 'Pauli images')
    return (u, z), W


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def clean(d):
    return {k: v for k, v in d.items() if v}


def primitive(d):
    if not d:
        return {}
    g = gcd(*d.values())
    if d[min(d)] < 0:
        g = -g
    return {k: a//g for k, a in d.items()}


def shifted(d):
    if not d:
        return {}
    t = tuple(-min(b) for b in zip(*(k for _, k in d)))
    return {(j, plus(k, t)): v for (j, k), v in primitive(d).items()}


def quotient(d, step, c):
    """At most one quotient by 1 - c a^i b^j. Check by multiplication."""
    i = int(step[1] > 0)
    top = max(p[i] for k, p in d)
    A = d.copy()
    P = {}
    while A:
        k, v = min(A)
        m = A.pop((k, v))
        if not m:
            continue
        P[k, v] = m
        w = plus(v, step)
        if w[i] > top:
            return None
        A[k, w] = A.get((k, w), 0)+m*c
    T = Counter(P)
    for (k, v), m in P.items():
        T[k, plus(v, step)] -= m*c
    check(clean(T) == d, 'binomial product')
    return P


def strip(d):
    row = shifted(d)
    for step in ((2, 0), (1, 0), (0, 2), (0, 1)):
        for c in (-1, 1):
            while len(row) > 1:
                P = quotient(row, step, c)
                if P is None:
                    break
                row = P
    return row


def det(rows, ids):
    B = Counter()
    for p in permutations(range(len(ids))):
        c = (-1)**sum(i > j for i, j in combinations(p, 2))
        k = (0, 0)
        for j, row in zip(p, rows):
            h, d = row[ids[j]]
            k, c = plus(k, h), c*d
        B[k] += c
    return clean(B)


def solve(M):
    """Use Cramer's rule. The solution parametrization may be oversized."""
    for d in reversed(range(1, 5)):
        for rows in combinations(M, d):
            for ids in combinations(range(4), d):
                pivot = det(rows, ids)
                if len(strip({(0, k): v for k, v in pivot.items()})) != 1:
                    continue
                Y = {}
                for j in range(4):
                    if j in ids:
                        continue
                    for k, v in pivot.items():
                        Y[j, j, k] = v
                    for i, h in enumerate(ids):
                        C = list(ids)
                        C[i] = j
                        for k, v in det(rows, C).items():
                            Y[h, j, k] = -v
                    for r in rows:
                        A = Counter()
                        for (i, l, k), m in Y.items():
                            if l == j:
                                A[plus(r[i][0], k)] += r[i][1]*m
                        check(not clean(A), 'Cramer relation')
                return Y
    return {(j, j, (0, 0)): 1 for j in range(4)}


def companions(J, W):
    M = defaultdict(list)
    for group in W.values():
        for f, t in group:
            r = [(XY[(i ^ f ^ 3) & 3], sign(t & i)) for i in range(4)]
            if r not in M[f & 124]:
                M[f & 124].append(r)
    u, z = J
    r = [(XY[(i ^ u) & 3], sign(z & i)) for i in range(4)]
    M[u & 124].append(r)
    Z = defaultdict(dict)
    R = []
    for f in range(0, 128, 4):
        for (i, j, k), m in solve(M[f]).items():
            Z[f+i][f+j, k] = m
        for r in M[f]:
            C = Counter()
            for i, (h, d) in enumerate(r):
                for (j, k), m in Z.get(i+f, {}).items():
                    C[j, plus(h, k)] += m*d
            if clean(C):
                R.append(strip(clean(C)))
    fixed = {min(r)[0] for r in R if len(r) == 1}
    def omit(r):
        return {k: c for k, c in r.items() if k[0] not in fixed}
    E = {i: s for i, r in Z.items() if (s := omit(r))}
    D = sorted({j for r in E.values() for j, k in r})
    return E, D, list(filter(bool, map(omit, R)))


def unique(rows):
    return [dict(t) for t in sorted(set(tuple(sorted(r.items())) for r in rows if r))]


def wedge_rows(J, W, Z, D, R):
    u, z = J
    pairs = [h for h in W if h.bit_count() == 2]
    def add(out, c, h, i, j):
        for (a, x), v in Z[i].items():
            for (b, y), w in Z[j].items():
                if a != b:
                    p = min(a, b), max(a, b)
                    out[p, plus(h, plus(x, y))] += c*v*w*(1 if a < b else -1)
    rows = []
    for r in R:
        for j in D:
            A = Counter()
            for (i, k), d in r.items():
                if i != j:
                    A[(min(i, j), max(i, j)), k] += d*(1 if i < j else -1)
            rows.append(shifted(clean(A)))
    A = Counter()
    for i in Z:
        if i ^ u in Z and i < i ^ u:
            add(A, sign(i & z), (0, 0), i ^ u, i)
    rows.append(shifted(clean(A)))
    for o in range(128):
        block = []
        inc = [Counter() for _ in range(7)]
        for h in pairs:
            B = Counter()
            for f, t in W[h]:
                v = o ^ f
                c = sign((f & t) ^ (v & t) ^ (z & f))
                if v < 4:
                    for s in Z:
                        r = s ^ u ^ f
                        if r in Z:
                            add(B, c*sign((z ^ t) & s), XY[v], r, s)
                if v in Z:
                    for s in range(4):
                        r = s ^ u ^ f
                        if r in Z:
                            add(B, 2*c*sign((z ^ t) & s), XY[s], v, r)
            i, j = [k for k in range(7) if h >> k & 1]
            B = clean(B)
            inc[i].update(B)
            inc[j].update(B)
            block.append((i, j, B))
        for i, j, B in block:
            F = Counter({k: 5*c for k, c in B.items()})
            F.subtract(inc[i])
            F.subtract(inc[j])
            rows.append(shifted(clean(F)))
    return unique(rows)


def pivot(rows):
    M = {}
    def eliminate(r, j):
        a, b = r[j], M[j][j]
        v = Counter({i: b*c for i, c in r.items()})
        v.subtract({i: a*c for i, c in M[j].items()})
        return primitive(clean(v))
    for r in sorted(rows, key=len):
        while r:
            j = min(r)
            if j not in M:
                M[j] = primitive(r)
                break
            r = eliminate(r, j)
    for j in sorted(M, reverse=True):
        for i in sorted(M[j].keys() & M.keys()-{j}):
            if i in M[j]:
                M[j] = eliminate(M[j], i)
    return list(M.values())


def prove(pairs, rows):
    U = set(pairs)
    T = unique(strip(r) for r in rows)
    for b in (0, 0, 0, 1, 1):
        while True:
            kill = {min(v)[0] for v in T if len(v) == 1}
            if not kill:
                break
            U -= kill
            T = unique(strip({k: c for k, c in v.items() if k[0] in U}) for v in T)
        if not U:
            return
        W = [{(p, plus(h, k)): d for (p, h), d in r.items()}
             for r in T for k in product(range(b+1), repeat=2)]
        T = unique(strip(v) for v in pivot(W))
    check(not U, ('minors remaining', U))


def case(key, t):
    X, Z = frame(key, t)
    J, W = operators(X, Z)
    T, D, R = companions(J, W)
    Q = wedge_rows(J, W, T, D, R)
    pairs, rows = defaultdict(list), defaultdict(list)
    for i, j in combinations(D, 2):
        pairs[(i ^ j) & 124].append((i, j))
    for row in Q:
        f, = {(i ^ j) & 124 for (i, j), k in row}
        rows[f].append(row)
    for f, P in pairs.items():
        prove(P, rows[f])
    result = len(D), len(Q), sum(map(len, pairs.values()))
    print(key, t, result, flush=True)
    return result


def main():
    five.exceptions()
    for k, t in ((0, 8), (1, 8), (1, 9), (2, 6), (3, 1), (4, 15)):
        case(five.TARGETS[k], t)
    print('Five-check exclusion verified.')


if __name__ == '__main__':
    main()
