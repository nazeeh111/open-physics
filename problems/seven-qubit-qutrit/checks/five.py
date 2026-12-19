"""Standalone integer tests for the five-site cycle with two fixed sites."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import json
import sys


def require(p, msg):
    if not p:
        raise ValueError(msg)


D = 10**14
INPUT = Path(__file__).resolve().with_name('five.txt')
OPEN = {'11023', '12012', '12014', '12123'}


def census():
    out = set()
    for a, b in combinations_with_replacement(range(3), 2):
        for Q in combinations_with_replacement(range(5), 3):
            variants = []
            for h in range(1, 5):
                u, v = sorted(min(i*h%5, -i*h%5) for i in (a, b))
                variants.append((u, v, *sorted(h*i%5 for i in Q)))
            out.add(''.join(map(str, min(variants))))
    return out


def slots(code):
    a, b, *q = map(int, code)
    t = (a+b, b-a, a-b, -a-b)
    return [[(j-i)%5 for i in t] for j in q]


def early(code):
    h = Counter(z for L in slots(code) for z in L)
    return any(v > (6 if k else 8) for k, v in h.items())


def turn(x):
    return ((x << 1) & 31) | (x >> 4)


def orbit(x):
    v = []
    while x not in v:
        v.append(x)
        x = turn(x)
    return v


def reflect(x):
    return sum(((x >> j) & 1) << ((-j)%5) for j in range(5))


def full_rank(A):
    n = len(A)
    require(all(len(r) == n and all(type(a) is int for a in r) for r in A),
            'frame format')
    basis = {}
    for row in A:
        v = [q%1009 for q in row]
        for j, r in basis.items():
            v = [(a-v[j]*b)%1009 for a, b in zip(v, r)]
        t = next((i for i, a in enumerate(v) if a), None)
        require(t is not None, 'singular frame')
        f = pow(v[t], -1, 1009)
        basis[t] = [a*f%1009 for a in v]


@cache
def bases():
    with INPUT.open(encoding='ascii') as src:
        return json.loads(next(src))


@cache
def frame(k):
    X = [i for i in range(32) if i == reflect(i) and (k == 0 or len(orbit(i)) == 5)]
    require(len(X) == len(set(min(orbit(i)) for i in X)) == (6 if k else 8),
            'orbit transversal')
    A = bases()[str(k)]
    require(len(A) == len(X), 'frame size')
    full_rank(A)
    V = []
    for col in zip(*A):
        v = {}
        for x, a in zip(X, col):
            if not a:
                continue
            for h, y in enumerate(orbit(x)):
                v[y] = (a, -k*h%5)
        w, = set(x.bit_count() for x in v)
        V.append((w, v))
    return V


def columns(code, drop):
    q = slots(code)
    entire = [[(i, u, t) for u, k in enumerate(row)
               for t in range(len(frame(k)))] for i, row in enumerate(q)]
    d = [tuple(z) for z in drop]
    require(all(len(z) == 3 and all(type(t) is int for t in z)
                and 0 <= z[0] < 3 for z in d), 'drop format')
    require(len(d) == len(set(d)) <= 2 and
            all(z in entire[z[0]] for z in d), 'omitted rows')
    if len(d) == 2:
        i = d[0][0]
        h = d[1][0]
        require(i == h and q.count(q[i]) >= 2, 'two rows require a plane')
        w = [frame(q[g][u])[r][0] for g, u, r in d]
        require(sum(w) != 5, 'zero determinant winding')
    return [[(u, q[i][u], t) for i, u, t in L if (i, u, t) not in d]
            for L in entire]


def charge(v):
    u, k, t = v
    return 49*frame(k)[t][0] + 7*(u&1) + (u>>1)


def movers():
    R = []
    for x, z in product(range(32), repeat=2):
        a, b = x, z
        s = []
        for _ in range(5):
            s.append((a, b))
            a, b = turn(a), turn(b)
        if (x|z).bit_count() <= 2 and (x, z) == min(s):
            R.append((x, z))
    require(len(R) == 22, 'error count')
    return R


ERR = movers()


def floor5(a, b):
    # floor((a+b (sqrt(5)-1)/2)/D)
    h = isqrt(5*b*b)
    return (2*a - b + (h if b >= 0 else -1-h)) // (2*D)


@cache
def forms(k, t, l, v):
    X = frame(k)[t][1]
    Y = frame(l)[v][1]
    out = []
    for x, z in ERR:
        c = [0]*5
        for a, (u, p) in Y.items():
            if a^x in X:
                s, r = X[a^x]
                c[(p-r)%5] += u*s*(-1)**((a&z).bit_count())
        e = floor5(2*c[0]-c[2]-c[3], c[1]+c[4]-c[2]-c[3])
        f = floor5(c[1]-c[4], c[2]-c[3])
        for j, n in enumerate((e, f)):
            if n:
                out.append((x, z, j, n))
    return out


@cache
def row(A, B):
    u, k, t = A
    r, l, v = B
    return {(x, z, u^r, b, j): n*(-1)**((r&b).bit_count())
            for x, z, j, n in forms(k, t, l, v) for b in range(4)
            if (x | z).bit_count() + ((u ^ r) | b).bit_count() <= 2}


def positive(A, lab):
    # The stored lower triangle is a lower bound in Loewner order.
    n = len(A)
    for i in range(n):
        p = A[i][i]
        require(p > 0, ('pivot', lab, i, p))
        for j in range(i+1, n):
            u = A[j]
            h = u[i]
            if h:
                for k in range(i+1, j+1):
                    u[k] -= h*A[k][i]//p
            u[j] -= n
    return n


def mixed(B, L, T, code):
    joint = len(L) == 3
    sectors = defaultdict(list)
    for i, j in L:
        for a, x in enumerate(B[i]):
            for b, y in enumerate(B[j]):
                sectors[charge(x)-charge(y)].append((i, j, a, b))
    W = {}
    count = 0
    for m, S in sorted(sectors.items()):
        n = len(S)
        require(n*2*211*2 < 10**7, 'rounding budget')
        A = []
        entries = defaultdict(list)
        for h, u in enumerate(S):
            a, b, i, j = u
            v = []
            for k in range(h+1):
                w = next(T)
                W[u, S[k]] = W[S[k], u] = w
                v.append(-10**12*w)
            v[-1] -= 10**7
            A.append(v)
            for e, z in row(B[a][i], B[b][j]).items():
                for s in ((1, 2) if a == 0 else (a,)) if joint else (0,):
                    entries[s, e].append((h, -z if joint and not a else z))
        for q in entries.values():
            for j, (h, z) in enumerate(q):
                for k, y in q[:j+1]:
                    A[h][k] += z*y
        count += positive(A, (code, L, 'domination', m))
    return W, count, len(sectors)


def replay(code, data):
    drop, table, indices = data
    require(all(type(x) is int for x in table+indices), 'integer witness')
    require(all(abs(i) <= len(table) for i in indices), 'witness index')
    entries = [0]+table
    T = iter(entries[t] if t >= 0 else -entries[-t] for t in indices)
    B = columns(code, drop)
    W, total, blocks = mixed(B, [(i, i) for i in range(3)], T, code)
    for i, j in combinations_with_replacement(range(3), 2):
        h = defaultdict(list)
        if i != j:
            Z, n, e = mixed(B, [(i, j)], T, code)
            total += n
            blocks += e
        for a, x in enumerate(B[i]):
            for b, y in enumerate(B[j]):
                if i == j and b < a:
                    continue
                h[charge(x)+charge(y)].append((a, b))
        for m, S in h.items():
            R = []
            for k, (a, b) in enumerate(S):
                v = []
                for c, d in S[:k+1]:
                    if i == j:
                        w = sum(W[(i, i, s, u), (i, i, t, r)]
                                for s, r in ((a, b), (b, a))[:1 if a == b else 2]
                                for t, u in ((c, d), (d, c))[:1 if c == d else 2])
                    else:
                        w = Z[(i, j, a, d), (i, j, c, b)]
                        w += W[(i, i, a, c), (j, j, d, b)]
                        w += W[(i, i, c, a), (j, j, b, d)]
                    v.append(10**6*w)
                R.append(v)
            total += positive(R, (code, i, j, 'rearranged', m))
            blocks += 1
    require(next(T, None) is None, 'trailing witness')
    print('Five-cycle', code, 'blocks', blocks, 'pivots', total, flush=True)
    return blocks, total


def main(cases):
    universe = census()
    simple = {c for c in universe if early(c)}
    require(len(universe) == 58 and len(simple) == 6 and OPEN <= universe-simple,
            'case census')
    checked = universe-simple-OPEN
    require(all(c in checked for c in cases), 'unknown case')
    rows = {}
    with INPUT.open(encoding='ascii') as src:
        next(src)
        for line in src:
            tag, data = json.loads(line)
            require(tag in checked and tag not in rows, 'spectrum')
            rows[tag] = replay(tag, data) if not cases or tag in cases else None
    require(set(rows) == checked, 'incomplete table')
    if not cases:
        sums = tuple(map(sum, zip(*rows.values())))
        require(sums == (35034, 332829), 'coverage totals')
        print('Five-cycle coverage', len(simple), 'by dimension,',
              len(rows), 'by quartics. Remaining', sorted(OPEN),
              'totals', sums)


if __name__ == '__main__':
    main(sys.argv[1:])
