"""Small, independent calculations behind the paper. No state search."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
check_path = ROOT/'checks'/'solve.py'
solver = runpy.run_path(str(check_path))
auditor = runpy.run_path(str(ROOT/'audit'/'verify.py'))


def check(x, reason):
    if not x:
        raise ValueError(reason)


def multiplier():
    # The sum of commutation signs against the three axes on a site is 3 or -1.
    counts = [0]*8
    for f in product(range(4), repeat=7):
        w = 7-f.count(0)
        counts[w] += 1
        local = [sum(1 if x in (0, a) else -1 for a in (1, 2, 3)) for x in f]
        k1 = sum(local)
        k2 = sum(a*b for a, b in combinations(local, 2))
        check((3+k2)*(1+(-1)**w) == 384*(w == 0)+128*(w == 2), 'spin channel')
        lhs = 10+4*k1+2*k2-4*(-1)**w*(1+k1)
        check(lhs == 128*([3, 3, 1, 1, 0, 0, 0, 0][w]), 'simplex row')
    check(counts == [comb(7, w)*3**w for w in range(8)], 'weight multiplicities')
    print(sum(counts), 'Pauli multipliers and the scalar identity')


def spectrum():
    # Build the frame as a Gram matrix on the 39 nonzero columns, scaled by 6.
    labels = [0, 1, 2, 125, 126, 127]
    matrix = []
    for i, j in combinations(range(7), 2):
        for p, q in product((1, 2, 3), repeat=2):
            x = ((p != 3) << i)+((q != 3) << j)
            z = ((p != 1) << i)+((q != 1) << j)
            k = (x & z).bit_count()
            M = [int(u == v ^ x)*(-1)**((v & z).bit_count()+k//2)
                 for u, v in product(labels, repeat=2)]
            tr = sum(M[::7])
            F = [6*u-(tr if i % 7 == 0 else 0) for i, u in enumerate(M)]
            if any(F):
                vector = [0]*72
                start = 36*(k % 2)
                vector[start:start+36] = F
                matrix.append(vector)
    check(len(matrix) == 39, 'zero columns')
    n = len(matrix)

    def inner(a, b):
        t, r = divmod(sum(x*y for x, y in zip(a, b)), 6)
        check(r == 0, 'unexpected denominator')
        return t

    F = [[inner(a, b) for a in matrix] for b in matrix]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    eigen = [240]+[144]*4+[112, 48, 48]
    for power in range(1, 9):
        C = [[sum(x*y for x, y in zip(a, b)) for b in F] for a in C]
        check(sum(C[j][j] for j in range(n)) == sum(v**power for v in eigen),
              ('power sum', power))
    check(auditor['rank']([[(v, 0) for v in row] for row in matrix]) == 8,
          'spectral rank')
    print('Rank 8 and eight exact power sums for the nonzero spectrum', list(map(str, [Q(v, 6) for v in eigen])))


def frame(d):
    # These artificial restricted forms test recovery with nonzero spin overlap.
    # They are not assumed to have physical Pauli realizations.
    Z = (0, 0)
    h = [(10, 0, 2)]+[(5, 0, -3)]*4
    for i, count in enumerate((22, 25, 25)):
        for j in range(count):
            phase = i < d-3 and j < (9, 10, 12)[i]
            h.append((0, i, (0, 4) if phase else 4))
    h.extend([(0, 0, 0)]*(190-len(h)))
    ops = {}
    expected = {}
    for key, (r, i, x) in zip(['IIIIIII']+auditor['PAIRS'], h):
        v = x if isinstance(x, tuple) else (x, 0)
        A = [[(r, 0) if j == k else Z for k in range(6)] for j in range(6)]
        p, q = (i+1) % 3, (i+2) % 3
        A[2*p+1][2*q] = v
        A[2*q+1][2*p] = auditor['neg'](v)
        A[2*q][2*p+1] = auditor['conj'](v)
        A[2*p][2*q+1] = auditor['neg'](auditor['conj'](v))
        ops[key] = A
        expected[key] = Q(r, 10)
    rows = auditor['exterior'](ops)
    basis = solver['basis'](rows)[1]
    src, co = auditor['coordinates'](ops)
    check(len(src) == len(basis) == 1+d, 'real rank')
    check(solver['scalars'](rows, basis) == list(expected.values()), 'Pfaffian recovery')
    check(auditor['forced'](ops, src, co) == expected, 'trace recovery')
    print('Scalar recovery in a synthetic frame of real dimension', d)


def rank(A):
    W = [list(v) for v in A]
    n = len(W[0])
    t = 0
    for i in range(n):
        j = next((j for j in range(t, len(W)) if W[j][i]), None)
        if j is None:
            continue
        W[j], W[t] = W[t], W[j]
        for h in range(t+1, len(W)):
            if W[h][i]:
                W[h] = [x*W[t][i]-y*W[h][i] for x, y in zip(W[h], W[t])]
        t += 1
    return t


def determinant(A):
    # Fraction-free elimination on the specific eight-by-eight minors.
    a = [list(r) for r in A]
    sign = prev = 1
    for i in range(7):
        j = next((k for k in range(i, 8) if a[k][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for j in range(i+1, 8):
            for k in range(i+1, 8):
                a[j][k], r = divmod(a[i][i]*a[j][k]-a[j][i]*a[i][k], prev)
                check(r == 0, 'Bareiss division')
        prev = a[i][i]
    return sign*a[7][7]


def matrix_of(u, v):
    a, b, c, d = u[:3], u[3:], v[:3], v[3:]
    columns = []
    for i in range(3):
        for j in range(3):
            if i == j == 2:
                continue
            def y(e, f):
                r = [0]*6
                r[i] += f[j]
                r[3+j] -= e[i]
                if i == j:
                    r[2] -= f[2]
                    r[5] += e[2]
                return r
            columns.append(y(a, b)+y(c, d))
    return list(zip(*columns))


def quartic():
    # Specialize the pencil to four integer covectors. Include all 495 maximal minors.
    u, v = (1, 2, 0, 2, 1, 3), (1, -1, 2, 2, 3, 1)
    w, x = (1, -1, 0, -1, 2, 2), (3, 1, -1, 3, -1, 3)
    def step(t, a, b):
        return [t*s-r for s, r in zip(a, b)]
    mats = [matrix_of(step(t, u, w), step(t, v, x)) for t in range(9)]
    check(rank(matrix_of(u, v)) == 8, 'regular leading probe')
    check(rank(matrix_of(u, u)) < 8, 'dependent inputs')
    # The degree-four divisor has values given here, up to a common scalar.
    den = [-52*t**4-36*t**3+85*t*t+54*t-3 for t in range(9)]
    count = 0
    rows = []
    for places in combinations(range(12), 8):
        f = [determinant([M[i] for i in places]) for M in mats]
        if not any(f):
            continue
        count += 1
        # Nine evaluations determine a degree-eight polynomial.
        # Its quotient by the quartic must agree with a quartic at these points.
        g = [Q(a, b) for a, b in zip(f, den)]
        rows.append(g[:5])
        for _ in range(5):
            g = [a-b for a, b in zip(g[1:], g)]
        check(not any(g), 'quartic remainder')
    check(count == 357, 'specialization')
    check(rank(rows[:25]+rows[-25:]) == 5, 'quotients span all quartics')
    print('All 495 maximal minors, 357 nonzero, common divisor of degree four')


if __name__ == '__main__':
    multiplier()
    spectrum()
    for d in range(3, 7):
        frame(d)
    quartic()
