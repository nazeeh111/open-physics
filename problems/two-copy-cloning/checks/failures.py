#!/usr/bin/env python3
"""Exact tests for failures.tex. Run python3 -IB checks/failures.py.

The permutation test uses integer triples in the basis 1,s,s^2 modulo
the comparison cubic. It compares sparse vectors including their support.
The matrix checks use fractions. No external dependencies.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

ZERO = (0, 0, 0)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def times(n, x):
    return tuple(n*a for a in x)


def multiply_s(d, x):
    a, b, c = x
    return -d*(d-1)*c, a+(5*d*d-d-1)*c, b+2*c


def put(out, row, val):
    out[row] = plus(out.get(row, ZERO), val)
    if out[row] == ZERO:
        del out[row]


def total(*columns):
    out = {}
    for h in columns:
        for key, val in h.items():
            put(out, key, val)
    return out


def scale(n, x):
    return {row: times(n, v) for row, v in x.items()}


def swap(a):
    i, j, e = a
    return j, i, e


def permutations(d, rng):
    letters = list(product(range(d), repeat=3))
    active = [(i, i) for i in range(d)]
    choices = [(i, j) for i, j in product(range(d), repeat=2) if i != j]
    inactive = rng.sample(choices, d-1)
    a = {}
    for r in range(d):
        for i, v in enumerate(active):
            a[r, *v] = (r, i, i)
        for l, v in enumerate(inactive, 1):
            a[r, *v] = ((r-l) % d, r, (r-l) % d)
    assert len(a) == len(set(a.values())) == d*(2*d-1)
    pool = sorted(set(letters)-set(a.values()))
    rng.shuffle(pool)
    for t in letters:
        if t not in a:
            a[t] = pool.pop()
    assert set(a) == set(a.values()) == set(letters)
    return active, inactive, a, {t: swap(v) for t, v in a.items()}


def both(d, x, h, a, b):
    """Apply d^2 P_x by decoding computational coordinates and reinserting."""
    out = {}
    inv = [{v: k for k, v in g.items()} for g in (a, b)]
    for (i, j, u, v), val in h.items():
        if x in (0, 3):
            if (u if x == 0 else v)[:2] != (i, j):
                continue
            for r, s in product(range(d), repeat=2):
                key = (r, s, (r, s, u[2]), v) if x == 0 else (r, s, u, (r, s, v[2]))
                put(out, key, val)
        else:
            m, n = (u, v) if x == 1 else (v, u)
            (p, *left), (q, *right) = inv[0][m], inv[1][n]
            if (i, j) != (p, q):
                continue
            for r, s in product(range(d), repeat=2):
                m, n = a[r, *left], b[s, *right]
                put(out, (r, s, m, n) if x == 1 else (r, s, n, m), val)
    return out


def single(d, x, site, h):
    """Apply d times one standard test in the original coordinates."""
    out = {}
    player = site if x == 1 else 1-site
    for row, val in h.items():
        k = 2+player
        if row[site] != row[k][site]:
            continue
        for r in range(d):
            t = list(row)
            t[site] = r
            local = list(row[k])
            local[site] = r
            t[k] = tuple(local)
            put(out, tuple(t), val)
    return out


def rectangles(h, x, size, count):
    """Check disjoint rank-one blocks in the Schmidt matrix."""
    groups = {}
    for (i, j, a, b), val in h.items():
        if x == 2:
            a, b = b, a
        groups.setdefault((i, a), {})[j, b] = val
    seen = {}
    for row in groups.values():
        assert len(row) == size and len(set(row.values())) == 1
        key = tuple(sorted(row))
        if key not in seen:
            seen[key] = [row, 0]
        assert seen[key][0] == row
        seen[key][1] += 1
    assert len(seen) == count and all(n == size for _, n in seen.values())
    assert len(set().union(*seen)) == count*size
    return set(groups), set().union(*seen)


def physical(d):
    active, inactive, a, b = permutations(d, Random(7600+d))
    # All amplitudes have the common factor 1/(d*D) removed.
    D = 2*d*(d-1)
    one = (D, 0, 0)
    k = times(2*d, (5*d*d-d-1, 2, -1))
    y = times(d-1, (d-5*d*d, -1, 1))
    assert multiply_s(d, k) == times(d, one)
    assert multiply_s(d, y) == plus(y, times(2*d, one))
    assert multiply_s(d, one) == plus(plus(one, times(d-1, k)), times(2*d, y))
    columns = [{} for _ in range(4)]
    good, fail = {}, {}
    for i, j in product(range(d), repeat=2):
        for l in range(d):
            put(columns[0], (i, j, (i, j, l), (l, l, l)), y)
            put(columns[3], (i, j, (l, l, l), (i, j, l)), y)
        for out, group, val in [(good, active, one), (fail, inactive, k)]:
            for v in group:
                put(out, (i, j, a[i, *v], b[j, *v]), val)

    def transpose(h):
        return {(i, j, v, u): c for (i, j, u, v), c in h.items()}

    columns[1] = total(good, fail)
    columns[2] = transpose(columns[1])
    S = total(*columns)
    assert S
    for x, h in enumerate(columns):
        assert both(d, x, h, a, b) == scale(d*d, h)
        target = {r: plus(times(d*d, v), multiply_s(d, v)) for r, v in h.items()}
        assert both(d, x, S, a, b) == target
        if x in (1, 2):
            g, c = (good, fail) if x == 1 else (transpose(good), transpose(fail))
            for site in (0, 1):
                assert single(d, x, site, g) == scale(d, g)
                assert single(d, x, site, c) == {}
            sides = rectangles(g, x, d, d)
            other = rectangles(c, x, d, d-1)
            assert all(not s & t for s, t in zip(sides, other, strict=True))
    wrong = dict(a)
    u, v = (0, *active[0]), (1, *active[0])
    wrong[u], wrong[v] = a[v], a[u]
    assert both(d, 1, columns[1], wrong, b) != scale(d*d, columns[1])
    return len(S)



def matrix(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def T(A):
    return list(map(list, zip(*A, strict=True)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True) if x and y)


def mm(A, *others):
    for B in others:
        BT = T(B)
        A = [[dot(r, c) for c in BT] for r in A]
    return A


def linear(*pairs):
    n, m = len(pairs[0][1]), len(pairs[0][1][0])
    assert all(len(A) == n and len(A[0]) == m for _, A in pairs)
    return matrix(n, m, lambda i, j: sum(t*A[i][j] for t, A in pairs))


def sub(A, B):
    return linear((1, A), (-1, B))


def ip(A, B):
    return sum(dot(a, b) for a, b in zip(A, B, strict=True))


def norm2(A):
    return ip(A, A)


def identity(n):
    return matrix(n, n, lambda i, j: int(i == j))


def kron(A, B):
    n, m = len(B), len(B[0])
    return matrix(len(A)*n, len(A[0])*m,
                  lambda i, j: A[i//n][j//m]*B[i % n][j % m])


def selection(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def flip(A, d):
    """Transpose just the d by d array of blocks."""
    n = len(A)//d
    return matrix(d*n, d*n, lambda i, j: A[j//n*n+i % n][i//n*n+j % n])


def transpose_residual(A, d):
    return flip(T(A), d)


def trace_first(A, d):
    n = len(A)//d
    return matrix(n, n, lambda i, j: sum(A[r*n+i][r*n+j] for r in range(d)))


def gram_check(values):
    """Include negative signs and a repeated zero. Check exact Schur pivots."""
    def kernel(a, b):
        x, y = abs(a), abs(b)
        return Q(4*x*y, (x+y)**2) if x or y else Q(1)

    n = len(values)
    g = matrix(n, n, lambda i, j: kernel(values[i], values[j]))
    r = [v.copy() for v in g]
    for i in range(n):
        assert g[i][i] == 1 and r[i][i] >= 0
        if not r[i][i]:
            assert not any(r[i])
        else:
            r = matrix(n, n, lambda j, k: r[j][k]-r[j][i]*r[i][k]/r[i][i])
    assert not any(any(row) for row in r)
    return g


def exact_matrices(d):
    """Use a dense reflection, controlled rotations and a nontrivial private swap."""
    n = 2*d
    size = n*d
    private = [[0, 1], [1, 0]]
    I = identity(d)
    v = list(range(1, n+1))
    O = matrix(n, n, lambda i, j: int(i == j)-Q(2*v[i]*v[j], dot(v, v)))
    good = n-2
    rotations = []
    for i in range(n):
        x, y = [(1, 0), (Q(4, 5), Q(3, 5))][i % 2] if i < good else (0, 1)
        D = identity(d)
        D[0][0], D[0][1], D[1][0], D[1][1] = x, y, -y, x
        rotations.append(D)
    A = matrix(size, size, lambda i, j: O[i % n][j % n]*rotations[j % n][i//n][j//n])
    assert mm(T(A), A) == identity(size)
    K = linear((Q(1, d), trace_first(A, d)))
    E = mm(T(K), K)
    assert all(E[i][j] == 0 for i, j in product(range(n), repeat=2) if i != j)
    assert [i for i in range(n) if E[i][i] >= Q(1, 2)] == list(range(good))
    rows = [r*n+i for r in range(d) for i in range(good)]
    other = sorted(set(range(size))-set(rows))
    V = selection(O, range(n), range(good))
    assert mm(T(V), V) == identity(good)
    assert mm(T(V), K) == matrix(good, n, lambda i, j: int(i == j)*Q(
        2*rotations[j][0][0]+d-2, d))
    A0 = kron(I, V)
    S = kron(matrix(d*d, d*d, lambda i, j: int(i == j % d*d+j//d)), private)
    R = mm(T(A), S, A)
    R1 = mm(T(A0), S, A0)
    assert R == T(R) and mm(R, R) == identity(size)
    active = selection(A, range(size), rows)
    bell = kron([[int(i//d == i % d)] for i in range(d*d)], identity(2))
    # This map is sqrt(d) times the paper's T.
    U = mm(T(A0), bell)
    assert flip(R1, d) == mm(U, private, T(U))
    assert flip(R1, d) != mm(U, T(U))
    rng = Random(2390+d)
    eig = [-5, 2, 0, 1][:good]
    X = matrix(n, n, lambda i, j: int(i == j)*eig[i] if i < good and j < good
               else rng.randint(-3, 3))
    for i in range(n):
        for j in range(i):
            X[j][i] = X[i][j]
    Y = selection(X, range(good), range(good))
    Z = matrix(n, good, lambda i, j: 0 if i < good else X[i][j])
    M, N, Z0 = [kron(I, H) for H in (X, Y, Z)]
    B = mm(R, M)
    JB = transpose_residual(B, d)
    assert JB == mm(M, flip(R, d))
    C = selection(B, rows, rows)
    JC = transpose_residual(C, d)
    assert JC == selection(JB, rows, rows)
    L = norm2(sub(C, JC))
    t = Q(2, 5)
    B1, B2 = selection(B, other, rows), selection(JB, other, rows)
    B3 = selection(B, other, other)
    rem = (norm2(linear((t, B1), (-1, B2)))/t+(1/t-1)*norm2(B3)
           + Q(1, 2)*norm2(sub(B3, transpose_residual(B3, d))))
    p0 = norm2(selection(X, range(good), range(n)))
    assert ip(B, JB)+rem == (d*t*p0+d/t*(norm2(X)-p0)+(1-t)*ip(C, JC)-t*L/2)
    gram = gram_check(eig)
    def link(A, B):
        return sum(gram[i % good][j % good]*A[i][j]*B[i][j]
                   for i, j in product(range(d*good), repeat=2))
    F = selection(mm(R, Z0), rows, range(d*good))
    assert C == linear((1, mm(selection(R, rows, rows), N)), (1, F))
    assert ip(C, JC)-Q(5, 16)*L <= link(C, JC)+5*norm2(F)
    u2, z2 = norm2(mm(sub(active, A0), N)), d*norm2(Z)
    const = mm(R1, N)
    diff = sub(C, const)
    # Compare after moving the radical term to one side and squaring.
    rest = link(diff, transpose_residual(diff, d))-8*u2-z2
    assert rest <= 0 or rest**2 <= 64*u2*z2

    def loss(B):
        v = mm(B, U)
        return sub(v, mm(S, v, private))
    p, q, w = loss(mm(active, N)), loss(mm(A0, N)), loss(mm(A, Z0))
    assert ip(mm(N, U), mm(N, U)) == norm2(Y)
    linear_part = 2*ip(C, transpose_residual(const, d))-ip(const, transpose_residual(const, d))
    assert linear_part == norm2(Y)-norm2(p)+Q(1, 2)*norm2(q)-ip(w, p)
    assert ip(w, p) != 0
    assert norm2(sub(p, q)) <= 4*d*u2 and norm2(w) <= 4*norm2(Z)
    print("Signed matrix, transfer, kernel and swap verified at d =", d)

    # The three weighted pairings used in the plus-coordinate argument.
    distinguished = False
    for i in range(good):
        M = kron(I, matrix(good, good, lambda j, k: int(i == j == k)))
        xf = mm(N, M)
        pf = loss(mm(active, xf))
        qf = loss(mm(A0, xf))
        wf = loss(mm(A, Z0, M))
        s1 = ip(mm(C, M), transpose_residual(const, d))
        s2 = ip(mm(const, M), JC)
        s3 = ip(mm(const, M), transpose_residual(const, d))
        base = eig[i]**2
        assert 2*(base-s1) == ip(pf, p)+ip(wf, p)
        assert 2*(base-s2) == ip(p, pf)+ip(w, pf)
        assert 2*(base-s3) == ip(qf, q)
        distinguished |= s1 != s2
    assert distinguished


def complex_bridge():
    """Unequal private dimensions. Use pairs of integer matrices for a Gaussian
    integer matrix. Suppress both factors of 1/2 in the phased Walsh gates,
    the Bell insertion scale and the 1/4 in both joint outcomes.
    """
    rng = Random(9849)
    phases = ((1, 0), (0, 1), (-1, 0), (0, -1))

    def gate(m):
        # Dimension 4m, with a phase on every input and every output.
        alpha = [rng.randrange(4) for _ in range(4*m)]
        beta = [rng.randrange(4) for _ in range(4*m)]

        def entry(i, j):
            if i % m != j % m:
                return 0, 0
            return phases[(alpha[i]+beta[j]+2*((i//m & j//m).bit_count())) % 4]
        return tuple(matrix(4*m, 4*m, lambda i, j: entry(i, j)[k]) for k in (0, 1))

    def cmul(v, w):
        a, b = v
        c, d = w
        return sub(mm(a, c), mm(b, d)), linear((1, mm(a, d)), (1, mm(b, c)))

    def real(v, conj=False):
        r, i = v
        j = [[0, -1], [1, 0]]
        return linear((1, kron(r, identity(2))), (-1 if conj else 1, kron(i, j)))

    def attach(v, m):
        # Stack rows in referee and physical order.
        return matrix(8*m, 2*m, lambda i, j: v[i % (4*m)][i//(4*m)*2*m+j])

    def test(m, site, accept):
        # Twice the standard Bell projection, or twice its complement.
        mag = 2 if site == 0 else 1

        def projection(i, j):
            a, r = divmod(i, 4*m)
            b, s = divmod(j, 4*m)
            ok = (r//m & mag == a*mag and s//m & mag == b*mag
                  and r-a*mag*m == s-b*mag*m)
            return int(ok) if accept else 2*int(i == j)-int(ok)
        return matrix(8*m, 8*m, projection)

    for site in (0, 1):
        A, B = gate(1), gate(2)
        for G, m in ((A, 1), (B, 2)):
            a = real(G)
            assert mm(T(a), a) == linear((4, identity(8*m)))
        x = tuple(matrix(2, 4, lambda i, j: rng.randint(-3, 3)) for _ in (0, 1))
        a = tuple(attach(v, 1) for v in A)
        b = tuple(T(attach(v, 2)) for v in B)
        h = cmul(cmul(a, x), b)
        real_a = attach(real(A), 2)
        actual = mm(real_a, real(x), T(attach(real(B, True), 4)))
        wrong = mm(real_a, real(x), T(attach(real(B), 4)))
        assert actual == real(h)
        assert norm2(actual) == norm2(wrong) == 2*(norm2(h[0])+norm2(h[1]))
        for ok in (True, False):
            A1, B1 = test(1, site, ok), test(2, 1-site, ok)
            A2, B2 = test(2, site, ok), test(4, 1-site, ok)
            expected = real(tuple(mm(A1, v, B1) for v in h))
            assert mm(A2, actual, B2) == expected
            assert norm2(mm(A2, wrong, B2)) != norm2(expected)
    print("Unequal complex inputs and the conjugation control verified.")



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    complex_bridge()
    gram_check([-3, -1, 0, 0, 1, 5, 12])
    for d in (2, 3):
        exact_matrices(d)
    for d in range(2, 8):
        print("d =", d, "eigenvector support", physical(d))
    print("Both standard outcomes, Schmidt blocks and negative controls verified.")
