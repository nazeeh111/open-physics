"""Integer checks of the conjugated third power for staggered transfers.

Here U is a rectangular integer matrix of norm at most sqrt(C). The
unnormalized tensor K=U(sqrt(H)⊗sqrt(H)) has integer entries. Scaling by
C^(-1/2) makes U a contraction. The test of the two disjoint contractions
does not need positivity of the realignment, though isometric examples
produce a positive realignment of rank one.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def mm(a, b):
    columns = tuple(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def gram(vectors):
    return mm(tuple(zip(*vectors)), vectors)


def trace(mat):
    return sum(row[j] for j, row in enumerate(mat))


def hs2(mat):
    return sum(v*v for row in mat for v in row)


def instance(n, a, b, rng, kind):
    X, A, B = map(range, (n, a, b))
    if kind == 'isometry':
        assert a*b >= n*n
        perm = rng.sample(range(a*b), n*n)
        mat = [[int(i == perm[j]) for j in range(n*n)] for i in range(a*b)]
        # An integer plane rotation with unequal singular coordinates.
        for _ in range(2):
            i, j = rng.sample(range(a*b), 2)
            row, col = mat[i], mat[j]
            mat = [[5*x for x in w] for w in mat]
            mat[i] = [3*x+4*y for x, y in zip(row, col)]
            mat[j] = [-4*x+3*y for x, y in zip(row, col)]
        C = 5**4
        assert gram(mat) == [[C*int(i == j) for j in range(n*n)] for i in range(n*n)]
    else:
        mat = [[rng.randint(-2, 2) for _ in range(n*n)] for _ in range(a*b)]
        C = hs2(mat)
    if kind == 'deficient':
        mat[0] = [0]*(n*n)
    g = [1, 2, 3][:n]
    if kind == 'uniform':
        g = [1]*n
    rng.shuffle(g)
    h = [i*i for i in g]
    H2 = sum(x*x for x in h)

    def u(i, j, r, s):
        return mat[i*b+j][r*n+s]

    def k(r, s, i, j):
        return u(i, j, r, s)*g[r]*g[s]

    space = tuple(product(X, X, A))
    R = [[sum(k(x, xp, i, q)*k(y, yp, ip, q) for q in B)
          for xp, yp, ip in space] for x, y, i in space]
    R3 = mm(mm(R, R), R)
    normal = backward = 0
    for (x, y, i), row in zip(space, R3):
        for (xp, yp, ip), entry in zip(space, row):
            factor = F(g[x]*g[yp], g[xp]*g[y])
            normal += (entry*factor)**2
            backward += (entry/factor)**2
    # Independently contract c'_1 to the left and c_3 to the right.
    left = []
    for x, a1, y in space2(X, A):
        tmp = []
        for r, b2, s in product(X, B, X):
            tmp.append(sum(h[x]*h[z]*h[s] * u(a1, b1, x, z) * u(a2, b2, z, s)
                           * u(a2, b1, y, r) for z, b1, a2 in product(X, B, A)))
        left.append(tmp)
    right = []
    for yp, a4, xp in space2(X, A):
        tmp = []
        for r, b2, s in product(X, B, X):
            tmp.append(sum(h[r]*h[z]*h[yp] * u(a3, b2, r, z) * u(a4, b3, z, yp)
                           * u(a3, b3, s, xp) for z, b3, a3 in product(X, B, A)))
        right.append(tmp)
    L, M = gram(left), gram(right)
    assert trace(L) <= H2**3*C**3
    assert trace(M) <= H2**3*C**3
    assert normal == trace(mm(L, M))
    assert normal <= trace(L)*trace(M) <= H2**6*C**6
    return normal != backward, normal != hs2(R3)


def space2(X, A):
    return product(X, A, X)


if __name__ == "__main__":
    rng = Random(312)
    count = reverse = raw = 0
    for n, a, b in [(2, 2, 2), (2, 3, 2), (2, 1, 3), (2, 2, 4), (3, 3, 3)]:
        for kind in ['isometry', 'general', 'deficient', 'uniform']:
            if kind == 'isometry' and n*n > a*b:
                continue
            for _ in range(8):
                t, r = instance(n, a, b, rng, kind)
                count += 1
                reverse += t
                raw += r
    assert reverse > count//3 and raw > count//3
    print(count, "exact contracted third powers,", reverse, "opposite "
          "conjugations and", raw, "unconjugated norms distinguished")


def phase_control():
    """Exact small Gaussian integers, as complex doubles below 2**53."""
    rng = Random(353)
    X = range(2)
    S = ((1, 1j), (1j, 1))
    pairs = list(product(X, X))
    V = [[S[r][x]*S[s][y].conjugate() for x, y in pairs] for r, s in pairs]
    VH = [[z.conjugate() for z in row] for row in zip(*V)]
    VT = list(zip(*V))
    assert mm(VH, V) == [[4*int(i == j) for j in range(4)] for i in range(4)]
    count = rejected = 0
    for _ in range(64):
        A = [[complex(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in pairs]
             for _ in range(3)]
        B = [[complex(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in pairs]
             for _ in range(3)]

        def rp(U, W):
            return [[sum(c[2*x+s].conjugate()*d[2*y+t] for c, d in zip(U, W))
                     for s, t in pairs] for x, y in pairs]

        base = rp(A, B)
        transformed = rp(mm(A, V), mm(B, V))
        assert transformed == mm(mm(VH, base), V)
        rejected += transformed != mm(mm(VT, base), V)
        count += 1
    assert count == rejected
    print(count, "complex similarities and", rejected, "transposed countertests")


if __name__ == "__main__":
    phase_control()
