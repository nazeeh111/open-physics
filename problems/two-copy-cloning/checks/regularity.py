#!/usr/bin/env python3
"""Exact tests for the regularity obstruction and the small comparison.

Python 3.10+ with the standard library. The finite examples below check
the formulas on actual matrices and include sign and orientation controls.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def transpose(a):
    return [list(v) for v in zip(*a, strict=True)]


def multiply(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(r, c, strict=True)) for c in cols] for r in a]


def scale(t, a):
    return [[t*x for x in row] for row in a]


def add(*args):
    return [[sum(g) for g in zip(*rows, strict=True)] for rows in zip(*args, strict=True)]


def tensor(a, b):
    return [[x*y for x in r for y in t] for r in a for t in b]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def triple(a, b, c):
    return multiply(multiply(a, b), c)


def axes(n):
    for row in eye(n):
        yield multiply(transpose([row]), [row])


def thresholds():
    # Root in s, with game value (4+s)/16.
    cubic = lambda x: x**3-2*x*x-17*x+2
    triple_bound = lambda x: x**3-x*x-20*x-12
    pointwise = lambda x: x*x-2*x-16
    lo = F(5197, 1000)
    assert cubic(lo) < 0 < cubic(F(51971, 10000))
    assert pointwise(lo) > 0
    assert triple_bound(F(5247, 1000)) < 0 < triple_bound(F(5248, 1000))
    a = 12/((lo-1)*(lo-2))
    b = 4/((lo-1)*(lo+2))
    assert a < F(179, 200) and b < F(133, 1000)
    for s in map(F, range(3, 7)):
        h = (s-1)*(s*s-4)
        p = 12/((s-1)*(s-2))
        q = 4/((s-1)*(s+2))
        assert (1-p-q)*h == triple_bound(s)
        assert (1-p-q/2)*h == pointwise(s)*(s+1)
        for x in map(F, range(-2, 3)):
            g = lambda z: s-2*z+(2/s)*(z*z-1)
            assert g(x)*g(-x) == s*s-4+(2/s)**2*(x*x-1)**2
    print("Thresholds and reciprocal polynomial verified.")


def low_dimension():
    a, b = F(179, 200), F(133, 1000)
    p, q, P, Q = F(15, 16), F(1, 48), F(2, 3), F(1, 9)
    assert p+3*q == P+3*Q == 1
    h, k = a/(p+2*q), b/(P+2*Q)
    assert h-k == F(287421, 376000)
    # Each row contains the denominator, then constant, linear, quadratic terms.
    polynomials = [
        (384000, 6803, -36348, 53865),
        (423000, 4040, 10941, 257760),
        (432000, 13606, -47151, 41625),
        (243648000000, 1500423680, -11136548529, 27195404292),
    ]
    for d, x, y, z in polynomials:
        assert d > 0 and z > 0 and 4*x*z > y**2

    def g(r):
        return (P*r+Q)*(1-h*(1-r))-b*r

    # After clearing denominators the degrees are at most four.
    for i in range(5):
        r = F(i, 4)
        t = 1-r
        u, v = p*r+2*q, P*t+2*Q
        actual = [(p*r+q)*(1-k*t)-a*r, g(r), u*v-a*r*v-b*t*u,
                  g(r)*g(t)-r*t*(h-k)**2*(P*r+Q)*(P*t+Q)]
        for j, (d, x, y, z) in enumerate(polynomials):
            w = r*t if j == 3 else r
            assert d*actual[j] == x+y*w+z*w*w
    print("All four integer polynomials checked by interpolation and discriminant.")


def edges():
    # The probes are in coordinates 0,1 when i=j and 2,3 when i!=j.
    def edge(i, j):
        return [[int({u, v} == {i, j}) for v in range(4)] for u in range(4)]

    M = [edge(0, 2), edge(1, 3)]
    L = [edge(1, 2), edge(0, 3)]
    data = []
    for i, j, e, f in product(range(2), range(2), [1, -1], [1, -1]):
        m, l = scale(e, M[i]), scale(f, L[j])
        x = next(u for u in range(4) if any(m[u]) and not any(l[u]))
        y = next(u for u in range(4) if any(l[u]) and not any(m[u]))
        assert scale(e, [m[x]]) == scale(f, [l[y]])
        assert sum(t*t for row in m for t in row) == 2
        assert sum(t*t for row in l for t in row) == 2
        sg = 1 if i == j else -1
        assert [2*int(v in (x, y))-1 for v in range(4)] == [sg, sg, -sg, -sg]
        data.append((sg, [e*(1-i), e*i, f*(1-j), f*j]))
    # Check annihilation on a monomial basis of the restricted variables.
    def average(indices):
        return sum(sg*prod(u[h] for h in indices) for sg, u in data)
    for d in range(4):
        for ids in combinations_with_replacement(range(4), d):
            assert average(ids) == 0
    assert average((0, 0, 2, 2)) == 4
    print("All 16 signed tests cancel through degree three and detect degree four.")


def interpolation():
    # Exact sampling controls for the general interpolation lemma.
    for q in [1, 2, 3, 4, 5, 12, 31, 64]:
        n = 4*q**3
        m = [n//(i*i) for i in range(1, q+1)]
        assert len(set(m)) == q and min(m) > 0
        for k in [n, n+1, 37*n]:
            x = F(1, k)
            coeff = [prod((x-F(1, b))/(F(1, a)-F(1, b)) for b in m if a != b)
                     for a in m]
            assert max(map(abs, coeff)) <= 2
            for j in range(q):
                assert sum(t*F(1, a)**j for t, a in zip(coeff, m, strict=True)) == x**j
            assert sum(abs(t)*a for t, a in zip(coeff, m, strict=True)) < 16*q**3
    print("Interpolation tests passed through 64 nodes.")


def quadratic_price():
    # All projections nonzero on both sides. Make P and Q noncommuting.
    I = eye(4)
    V = [[F(1-2*int(i == j), 2) for j in range(4)] for i in range(4)]
    assert multiply(V, V) == I
    P = list(axes(4))
    Q = [triple(V, p, V) for p in P]
    X = [scale(t, p) for p, t in zip(P, [2, 0, -1, 3], strict=True)]
    Y = [scale(t, q) for q, t in zip(Q, [-1, 5, 3, -2], strict=True)]
    C = [[2*V[i][j] for j in range(4)] for i in range(4)]
    r = sum(C[i][j]*trace(multiply(X[i], Y[j])) for i, j in product(range(4), repeat=2))
    norm = sum(trace(multiply(r, r)) for r in X+Y)
    T = [[F(0) for _ in range(32)] for _ in range(32)]
    for i, j in product(range(4), repeat=2):
        H = scale(C[i][j], multiply(P[i], Q[j]))
        for u, v in product(range(4), repeat=2):
            a, b = 4*i+u, 16+4*j+v
            T[a][b] = T[b][a] = H[u][v]
    D = sum(X+Y, [])
    L = [sum([scale(I[k][j], p) for j, p in enumerate(P)] +
             [scale(V[k][j], q) for j, q in enumerate(Q)], []) for k in range(4)]
    B = [add(X[i], *(scale(V[i][j], y) for j, y in enumerate(Y))) for i in range(4)]
    assert [multiply(transpose(D), l) for l in L] == B
    E, R = D, L
    for scalar, form in [(2, norm), (1, 2*r), (2, norm)]:
        assert trace(multiply(transpose(D), E)) == form
        assert add(*(multiply(transpose(l), t) for l, t in zip(L, R, strict=True))) == scale(scalar, I)
        E = multiply(T, E)
        R = [multiply(T, l) for l in R]
    # An off-support term in the second record table breaks the second moment.
    bad = sum(X+[add(Y[0], Q[1]), *Y[1:]], [])
    assert trace(multiply(transpose(bad), triple(T, T, bad))) != trace(multiply(transpose(bad), bad))
    print("All three moments verified on two noncommuting projection lists.")


def phase():
    # Two noncommuting projection lists on four labels with multiplicity two.
    # Orthogonal change O has diagonal 3/5 and skew part (4/5)J.
    J = [[0, 1], [-1, 0]]
    I, I4 = eye(2), eye(4)
    S = tensor(I, J)
    O = add(scale(F(3, 5), I4), scale(F(4, 5), S))
    assert multiply(O, transpose(O)) == I4
    p0 = list(axes(4))
    P = [tensor(r, I) for r in p0]
    Q = [tensor(triple(O, r, transpose(O)), I) for r in p0]
    assert multiply(P[0], Q[0]) != multiply(Q[0], P[0])
    C = [[1-2*int(i == j) for j in range(4)] for i in range(4)]
    Lam = add(*(scale(C[i][j], multiply(P[i], Q[j])) for i, j in product(range(4), repeat=2)))
    c, eta = F(7, 25), F(24, 25)
    J0 = scale(-1, tensor(S, I))
    assert Lam == add(scale(c, eye(8)), scale(-eta, J0))
    assert multiply(Lam, transpose(Lam)) == eye(8)
    A = tensor(I4, [[3, 1], [1, -2]])
    D = tensor(I4, [[0, -2], [-2, 1]])
    R = tensor(I4, [[2, 1], [1, 4]])
    X, Y = add(A, D), add(A, scale(-1, D))
    labels = [multiply(q, Y) for q in Q]
    B = [add(multiply(p, X), *(scale(F(C[i][j], 2), labels[j]) for j in range(4)))
         for i, p in enumerate(P)]
    target = add(*(triple(b, R, b) for b in B))
    kappa = 2+c
    U = add(scale(kappa, tensor(I, A)), scale(eta, tensor(J, D)))
    W = tensor(I, D)
    big = scale(1/kappa, add(triple(transpose(U), tensor(I, R), U),
                             scale(3, triple(W, tensor(I, R), W))))
    def compress(j):
        v = eye(8)+j
        return scale(F(1, 2), triple(transpose(v), big, v))
    assert compress(J0) == target and compress(scale(-1, J0)) != target
    assert sum(C[i][j]*trace(triple(P[i], X, labels[j]))
               for i, j in product(range(4), repeat=2)) == c*trace(multiply(X, Y))
    print("Eight-dimensional phase compression passed. Reversing its sign fails.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    thresholds()
    low_dimension()
    edges()
    interpolation()
    quadratic_price()
    phase()
