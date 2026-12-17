#!/usr/bin/env python3
"""Exact finite controls for the ball information and spectral comparisons."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod, factorial, comb


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def tr(A):
    return list(zip(*A, strict=True))


def mat(A, B):
    return [[dot(a, b) for b in tr(B)] for a in A]


def det(A):
    A = [list(map(F, row)) for row in A]
    d = F(1)
    for i, row in enumerate(A):
        # Here all tested determinants have nonzero leading minors.
        assert row[i]
        d *= row[i]
        for j in range(i+1, len(A)):
            c = A[j][i]/row[i]
            A[j] = [x-c*y for x, y in zip(A[j], row)]
    return d


def identity(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def indicator(x, y):
    return int(x == y)


def cross_symbol():
    axes = range(4)
    planes = list(combinations(axes, 2))
    checks = 0
    for v in [(1, 0, 0, 0), (1, -1, 3, 2), (2, 2, 2, 2), (5, -8, 13, 21)]:
        # Avoid normalizing by a square root.
        a = [[F(x*y, dot(v, v)) for y in v] for x in v]
        h = [[F(i == k, 2)-2*a[i][k] for k in axes] for i in axes]
        s = [[int(i == k)-2*a[i][k] for k in axes] for i in axes]
        def curl(i, j, k, l):
            return (h[i][k]*indicator(j, l)-h[i][l]*indicator(j, k)
                    - h[j][k]*indicator(i, l)+h[j][l]*indicator(i, k))
        D = [[curl(i, j, k, l) for k, l in planes] for i, j in planes]
        # Independent way to calculate action by a hyperplane reflection.
        assert D == [[s[i][k]*s[j][l]-s[i][l]*s[j][k]
                      for k, l in planes] for i, j in planes]
        assert mat(D, D) == identity(6)
        assert sum(D[j][j] for j in range(6)) == 0
        # Conjugation of the quadratic tests must be invertible even when
        # the basic faces are not in a frame adapted to the displacement.
        basis = [[int(i in (u, w)) for i in range(6)]
                 for u, w in combinations_with_replacement(range(6), 2)]
        gram = mat(mat(basis, D), tr(basis))
        G = [[x*x for x in row] for row in gram]
        # G G0^{-1} G = G0 without inverting a possibly singular leading minor.
        G0 = [[dot(u, w)**2 for w in basis] for u in basis]
        assert len(G0) == 21 and det(G0) == 2**15
        dirs = {tuple(z): i for i, z in enumerate(basis)}
        reps = [dirs[tuple(row)] for row in identity(6)]
        def hs_product(x, y):
            ans = sum(x[i]*y[i] for i in reps)
            for j, z in enumerate(basis):
                if j in reps:
                    continue
                i, k = [reps[t] for t in range(6) if z[t]]
                ans += (x[j]-x[i]-x[k])*(y[j]-y[i]-y[k])/F(2)
            return ans
        assert [[hs_product(x, y) for y in G] for x in G] == G0
        checks += 1
    print("Mixed Green tensors and 21-dimensional quadratic actions", checks)


def klein_average():
    # Proper signed permutations of three colors have the same tensor
    # averages through degree two as the adjoint of SU(2).
    rotations = []
    for p in permutations(range(3)):
        parity = (-1)**sum(x > y for x, y in combinations(p, 2))
        for eps in product((-1, 1), repeat=3):
            if prod(eps)*parity == 1:
                rotations.append([[eps[i]*int(p[i] == j) for j in range(3)]
                                  for i in range(3)])
    assert len(rotations) == 24
    for i, j, k, l in product(range(3), repeat=4):
        assert sum(g[i][j] for g in rotations) == 0
        assert sum(g[i][j]*g[k][l] for g in rotations) == 8*int(i == k and j == l)
    def centered_gram(Z):
        return [[dot(u, v) - 3*int(i == j) for j, v in enumerate(Z)]
                for i, u in enumerate(Z)]
    def inner(X, Y):
        return sum(dot(x, y) for x, y in zip(X, Y, strict=True))
    for seed in range(1, 12):
        X = [[F((seed*i+7*k)%11-5, seed+1) for k in range(3)] for i in range(6)]
        Y = [[F((2*seed-5*i+3*k)%13-6, seed+2) for k in range(3)] for i in range(6)]
        bilinear = [inner(X, mat(Y, g)) for g in rotations]
        assert sum(bilinear) == 0
        second = (sum(y*y for y in bilinear)/24 - inner(X, X) - inner(Y, Y) + 18)/2
        assert second == inner(centered_gram(X), centered_gram(Y))/6
    print("Color group rotations", len(rotations), "second-order tests", seed)


def wick_covariance():
    # Each coefficient is the covariance of two centered entries
    # of Z Z^t for n independent standard Gaussian color columns.
    pairs = list(combinations_with_replacement(range(6), 2))
    for n in (3, 8, 10, 14, 21, 52, 78, 133, 248):
        c = {(i, j, k, l): n*(int(i == k and j == l) + int(i == l and j == k))
             for i, j in pairs for k, l in pairs}
        # Compute the Hilbert-Schmidt sum in raw, unnormalized entries.
        # Off-diagonal entries occur twice in the symmetric trace.
        val = sum(F((2-int(i == j))*(2-int(k == l))*x*x, 4*n*n)
                  for (i, j, k, l), x in c.items())
        assert val == 21
        assert val/2 == F(21, 2)
    print("Projected quadratic norm squared", val, "entropy coefficient", val/2)


def add(x, i):
    return x[:i] + (x[i]+1,) + x[i+1:]


def shell():
    # Test the lattice shell formula d*(psi f) using an arbitrary
    # one-form and a separately chosen gradient on the observed shell.
    R = 2
    axis = range(4)
    sites = list(product(range(-R-1, R+2), repeat=4))
    def val(x):
        return sum((i+1)*c*c for i, c in enumerate(x)) + prod(x)
    def a(x, i):
        return (val(x)+3*i+5)**2 % 37
    def psi(x):
        return max(0, min(5, 9-dot(x, x)))
    def curl(x, i, j):
        return a(x, i)+a(add(x, i), j)-a(add(x, j), i)-a(x, j)
    for i, j in combinations(axis, 2):
        divergence = {}
        direct = 0
        for x in sites:
            if not (v := psi(x)):
                continue
            direct += v*curl(x, i, j)
            for e, sign in (((x, i), 1), ((add(x, i), j), 1),
                            ((add(x, j), i), -1), ((x, j), -1)):
                divergence[e] = divergence.get(e, 0) + sign*v
        boundary = {e: w for e, w in divergence.items() if w}
        assert all(dot(x, x) >= 1 for x, k in boundary)
        assert sum(w*a(x, k) for (x, k), w in boundary.items()) == direct
        assert sum(w*(val(add(x, k))-val(x)) for (x, k), w in boundary.items()) == 0
    print("Shell gradient identities", comb(4, 2))


def heat_filter():
    # In z=exp(-x), the probability density is (-log z)^7/7!.
    # Repeated integration by parts gives the following rational moments.
    def moment(k):
        s = F(1, k+1)
        for j in range(1, 8):
            s = F(j, k+1)*s
        return s/factorial(7)
    assert all(moment(k) == F(1, (k+1)**8) for k in range(64))
    for n in range(10):
        v = [comb(n, k)*sum((-1)**l*comb(n-k, l)*moment(k+l)
                            for l in range(n-k+1)) for k in range(n+1)]
        assert min(v) > 0 and sum(v) == 1
    for n in range(1, 7):
        gram = [[moment(i+j) for j in range(n)] for i in range(n)]
        assert det(gram) > 0
    print("Heat moments", 64, "Bernstein probability vectors", 10, "positive minors", 6)


def energy():
    # Radial Dirichlet energies divided by pi^2. The exterior contribution
    # for radius a is 2 a^8 integral_a^infinity t^(-5) dt.
    for a in (F(9, 10), F(1), F(11, 10)):
        inside = a**4/2
        outside = 2*a**8/(4*a**4)
        assert inside + outside == a**4
        assert (inside + outside)*a**(-8) == a**(-4)
    # Discretization slack in units of nu/200.
    assert 20-200//8 < 0 and 6-200//4 < -200//8 and 17-200 < -200//8
    print("Interior and exterior trial normalizations verified")


if __name__ == "__main__":
    cross_symbol()
    klein_average()
    wick_covariance()
    shell()
    heat_filter()
    energy()
