"""Check failure of a 15-parameter family of matrices for orthogonal records.
Use Python 3.10 or later. The directions test the matrix inequality
without imposing the orthogonality needed for physical records.
"""
from itertools import combinations_with_replacement
from math import lcm
from fractions import Fraction as F
from pathlib import Path
import json

C = [[1 if i == j or not i*j else -1 for j in range(4)] for i in range(4)]


def require(b):
    if not b:
        raise ArithmeticError('failed check')


def tr(a):
    return list(zip(*a, strict=True))


def times(a, k):
    return [[k*y for y in row] for row in a]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mat(a, b):
    cols = tr(b)
    return [[dot(x, y) for y in cols] for x in a]


def unit(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def norm2(a):
    return sum(u*u for row in a for u in row)


def gram(a):
    return mat(a, tr(a))


def orthogonal(data):
    signs, vv = data
    n = len(signs)
    require(n in (4, 8) and len(vv) == n-1)
    A = unit(n)
    scale = 1
    for i, a in enumerate(vv):
        v = [0]*i + a
        d = dot(v, v)
        require(d > 0 and len(v) == n)
        A = [[d*x - 2*f*y for x, y in zip(row, v)] for row in A for f in [dot(row, v)]]
        scale *= d
    A = [[x*y for x, y in zip(row, signs)] for row in A]
    require(gram(A) == times(unit(n), scale*scale))
    return A, scale


def split(a, r):
    return [a[i:i+r] for i in range(0, len(a), r)]


def mask(p, a):
    return [[x if p[i] == p[j] else 0 for j, x in enumerate(r)] for i, r in enumerate(a)]


def field(a, p, basis):
    f = [basis[i] for i in p]
    m = len(a)//4
    b = [[dot(w, u)//2 for u in tr(split(v, m))] for w, v in zip(f, a)]
    z = [[i*j//2 for i in w for j in y] for w, y in zip(f, b)]
    require(all(dot(w, u) % 2 == 0 for w, v in zip(f, a) for u in tr(split(v, m))))
    require(all(i*j % 2 == 0 for w, y in zip(f, b) for i in w for j in y))
    return f, b, z


def prices(a, b, z, f0, f1, mats):
    # Pairs are (power of the common denominator, integer matrix).
    K = mats[0]
    R = mat(K, mat(f1, tr(K)))
    return [(2, mat(z, tr(a))), (6, R), (8, mat(f0, R)),
            (6, mat(f0, gram(K))), (2, gram(b))] + [
        (4, mat(x, tr(y))) for x, y in combinations_with_replacement(mats, 2)]


def case(data):
    u, v, p, q = data
    a, b = orthogonal(u)
    c, d = orthogonal(v)
    n = len(a)
    require(n == len(c) == len(p) == len(q) and all(0 <= y < 4 for y in p+q))
    h = 4*lcm(b, d)
    U, V = times(a, h//b), times(c, h//d)
    e, x, u1 = field(U, p, times(unit(4), 2))
    f, y, v1 = field(V, q, C)
    A, B = mask(p, gram(x)), mask(q, gram(y))

    def trans(r, s):
        return [[C[i][j]*dot(g, l) for j, l in zip(q, s)] for i, g in zip(p, r)]

    m = [trans(U, V), trans(u1, V), trans(U, v1), trans(u1, v1)]
    w = [tr(m[k]) for k in (0, 2, 1, 3)]
    G = prices(U, x, u1, A, B, m)
    H = prices(V, y, v1, B, A, w)
    return U, V, p, q, e, f, x, y, h, m[0], G, H


def evaluate(r, v):
    U, V, p, q, e, f, x, y, h, T, G, H = r
    n = len(U)
    require(len(v) == 8*n)
    D, E = split(v[:4*n], n), split(v[4*n:], n)
    X, Y = tr(D), tr(E)
    total = norm2(D) + norm2(E)
    right = [[a+b for a, b in zip(u, w)] for u, w in zip(mat(D, x), mat(E, y))]
    twice = [dot([dot(i, j) for i, j in zip(e+f, X+Y)], col) for col in tr(U+V)]
    require(all(x % 2 == 0 for x in twice))
    left = [x//2 for x in twice]
    dif = [a-b for w, z in zip(right, split(left, n//4)) for a, b in zip(w, z)]
    pay = norm2(right)+dot(left, left)
    cost = dot(dif, dif)
    corr = sum(s*t for u, w in zip(mat(D, T), E) for s, t in zip(u, w))
    require(total > 0)
    den = h*h*total

    def poly(t):
        return t**3-2*t*t-17*t+2

    lo, hi = F(519704249, 10**8), F(51970425, 10**7)
    require(5 < lo < hi and poly(lo) < 0 < poly(hi))
    upper = hi-4*F(corr, den)-4*F(pay, den)/(hi-1)+4*F(cost, den)/(lo*lo-1)

    def mul(p, Z, M):
        return sum(Z[i][j]*M[i][j] for i in range(n) for j in range(n) if p[i] != p[j])

    R, L = gram(X), gram(Y)
    coeff = []
    for (r, a), (s, b) in zip(G, H, strict=True):
        require(r == s)
        coeff.append(F(mul(p, R, a)+mul(q, L, b), h**r * total))
    require(len(coeff) == 15)
    return [upper, *coeff]


def solve(rows, digits=24):
    # Invert a rational approximation and verify the sign for the exact system.
    m = len(rows)
    require(m == 16)
    grid = 10**digits

    def truncate(x):
        return F(int(x*grid), grid)

    M = [[1, *r[1:]] for r in rows]
    W = [[truncate(x) for x in row]+e for row, e in zip(tr(M), unit(m))]
    for i in range(m):
        k = max(range(i, m), key=lambda j: abs(W[j][i]))
        W[k], W[i] = W[i], W[k]
        z = W[i][i]
        require(z != 0)
        W[i] = [x/z for x in W[i]]
        for j in range(m):
            if i != j:
                r = W[j][i]
                W[j] = [x-r*y for x, y in zip(W[j], W[i])]
    J = [v[m:] for v in W]
    approx = [v[0] for v in J]
    # ||I-J M^t||_inf <= m ||J||_inf / grid.
    error = F(m, grid)*max(sum(map(abs, row)) for row in J)
    require(error < 1)
    rad = error*max(map(abs, approx))/(1-error)
    require(min(approx) > rad)
    # The exact solution is positive, so entrywise upper bounds can be summed.
    base = [r[0] for r in rows]
    top = dot(base, approx)+rad*sum(map(abs, base))
    require(top < -F(3, 10**7))
    return min(approx)-rad, top, rad


def check(file):
    records, tests = json.loads(Path(file).read_text())
    require(len(records) == 10 and all(0 <= i < len(records) for i, _ in tests))
    data = [case(u) for u in records]
    require(sum(len(z[0]) for z in data) == 72)
    rows = [evaluate(data[i], v) for i, v in tests]
    low, high, err = solve(rows)
    require(low > F(13265, 10**9) and err < F(1, 10**12))
    print('Frame size', sum(len(z[0]) for z in data), 'test vectors', len(tests))
    print('Weight lower bound times 10^9 rounded down', low*10**9//1)
    print('Loss upper bound times 10^10 rounded up', -((-high*10**10)//1))
    print('Weight error below 1/10^12', err < F(1, 10**12))
    return rows


if __name__ == '__main__':
    check(Path(__file__).with_name('price_family.json'))
