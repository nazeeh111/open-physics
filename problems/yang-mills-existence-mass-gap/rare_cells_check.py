"""Finite checks for rare local transitions.

Run with python3 -ISB rare_cells_check.py.  The arithmetic below tests
conditional powers, clipping, local time phases, and an actual finite
Wilson slice with a discrete gauge group.  It does not test the continuum
hypotheses, the pressure limit, or positivity of the physical gap.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def powers():
    # The points of this measure are correlated.  The two-point marginals
    # do not determine the moments used in the proof.
    samples = [
        (11, (F(1, 7), F(2, 9), F(1, 3))),
        (7, (F(1, 7), F(7, 8), F(1, 15))),
        (4, (F(2, 3), F(1, 18), F(1, 6))),
        (2, (F(3, 5), F(2, 9), F(1, 7))),
    ]

    def moment(m):
        return sum(w * prod(x**a for x, a in zip(row, m))
                   for w, row in samples) / 24

    tests = 0
    for j in range(3):
        for exponents in product((1, 3, 5, 7), repeat=2):
            row = list(exponents)

            def f(l):
                return moment(row[:j] + [l] + row[j:])

            values = [f(l) for l in range(29)]
            c = [b/a for a, b in zip(values, values[1:])]
            assert all(F(1, 18) <= a <= b <= 1 for a, b in zip(c, c[1:]))
            assert prod(c[2*k+1]/c[2*k] for k in range(4, 14)) <= 18
            for k in range(14):
                u = 2*k
                assert c[u+1]/c[u] == values[u]*values[u+2]/values[u+1]**2
                tests += 1

    # The ability to choose a power per cell matters for this argument.
    # For each prescribed k a two-atom measure violates the plateau there.
    for k in range(1, 17):
        r = F(1, 1024)
        M = lambda t: (r**t+r**(2*k+1))/(1+r**(2*k+1))
        assert M(2*k)*M(2*k+2) > 250*M(2*k+1)**2
        assert M(2*k+2)*M(2*k+4) <= 2*M(2*k+3)**2

    for x in range(120):
        z = F(x, 7)
        assert z*(z/(1+z))**2 <= z**2
        assert z/(1+z)**2 <= F(1, 4)
    return tests


def time_phases():
    # Matrix-valued Laurent polynomials with rational complex coefficients.
    # Track all matrix entries, including off-diagonal interference terms.
    def multiply(a, b):
        return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))
                     for i in range(2) for j in range(2))

    def adj(a):
        return tuple(a[j].conjugate() for j in (0, 2, 1, 3))

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def evolve(a, dt):
        # H = diag(0,1).  Quarter turns are exact in Gaussian integers.
        u = (1, 1j, -1, -1j)[dt % 4]
        return a[0], a[1]*u.conjugate(), a[2]*u, a[3]

    def scale(a, z):
        return tuple(z*x for x in a)

    R = (0, 1, 3, 1)
    X = add(multiply(adj(R), R), (1, 0, 0, 1))
    assert multiply(X, R) != multiply(R, X)
    for k in range(1, 6):
        for u in range(4):
            v = evolve(R, u)
            a = (1, 0, 0, 1)
            b = (1, 0, 0, 1)
            for _ in range(k):
                a = multiply(a, X)
                b = multiply(b, add(multiply(adj(v), v), (1, 0, 0, 1)))
            assert evolve(a, u) == b
            assert evolve(multiply(R, a), u) == multiply(v, b)

    # A genuine one-way transition: lowering has negative energy cost.
    H = (0, 0, 0, 1)
    A = (0, 0, 1, 0)
    for t in range(4):
        assert evolve(A, t) == scale(A, 1j**t)
    J = scale(add(A, adj(A)), .5)
    D = scale(add(A, scale(adj(A), -1)), -.5j)
    assert scale(add(multiply(J, D), scale(multiply(D, J), -1)), 1j) == (
        .5, 0, 0, -.5)
    assert multiply(H, adj(A)) == (0, 0, 0, 0)
    assert multiply(adj(A), H) == adj(A)

    for n in range(1, 12):
        for k in range(1, 8):
            vals = [0]*(n+1)
            vals[0] = 1
            # A factor with derivative bound j! has exponential
            # generating series 1 + x + ... + x^n through order n.
            for _ in range(2*k+2):
                vals = [sum(vals[:j+1]) for j in range(n+1)]
            assert vals[n]*factorial(n) == factorial(n)*comb(n+2*k+1, 2*k+1)

    for n in range(1, 40):
        for j in range(1, (n+1)//2):
            assert sum(comb(n, l) for l in range(j+1))*j**j*(n-j)**(n-j) <= n**n


def wilson_slice():
    # Spatial 2 by 2 with two directions, group {1,-1}, beta=log(2).
    # Forward links are distinct on this periodic multigraph.  Use
    # unnormalized Wilson kernels with all common constants removed.
    sites = range(4)
    dirs = range(2)

    def edge(x, d):
        return 2*x+d

    def shift(x, d):
        return x ^ (1 << d)

    def at(g, x):
        return (g >> x) & 1

    def gauge(g):
        return sum((at(g, x) ^ at(g, shift(x, d))) << edge(x, d)
                   for x in sites for d in dirs)

    orbits = sorted(set(gauge(g) for g in range(16)))
    assert len(orbits) == 8

    def key(x):
        return min(x ^ g for g in orbits)

    def move(x, a):
        return key(sum(at(x, edge(i, d)) << edge(i ^ a, d)
                       for i in sites for d in dirs))

    def defects(x):
        return sum(at(x, edge(i, 0)) ^ at(x, edge(shift(i, 0), 1)) ^
                   at(x, edge(shift(i, 1), 0)) ^ at(x, edge(i, 1))
                   for i in sites)

    basis = sorted(set(map(key, range(256))))
    assert len(basis) == 32
    mag = {i: 2**(4-defects(i)) for i in basis}
    tr = {(i, a): move(i, a) for i in basis for a in sites}
    K = {(i, j): mag[i]*mag[j]*sum(
            4**(8-bin(i ^ j ^ g).count("1")) for g in orbits)
         for i in basis for j in basis}
    assert all(K[i, j] == K[j, i] == K[tr[i, a], tr[j, a]]
               for i in basis for j in basis for a in sites)
    S = K
    for l in range(1, 7):
        shifts = [sum(S[i, tr[i, a]] for i in basis) for a in sites]
        assert min(shifts) > 0
        sector = [sum((-1)**bin(p & a).count("1")*shifts[a]
                      for a in sites) for p in sites]
        assert all(0 < u <= sector[0] for u in sector)
        assert sum(sector) == 4*shifts[0]
        if l < 6:
            S = {(i, j): sum(S[i, z]*K[z, j] for z in basis)
                 for i in basis for j in basis}
    return len(basis)


if __name__ == "__main__":
    print(powers(), "tilted moment ratios, 16 failures at prescribed powers")
    time_phases()
    print("Time translations, lowering, clipping, derivative factors and Hamming bounds passed")
    print(wilson_slice(), "gauge orbits on a discrete Wilson slice, 6 powers and 4 shifts")
    print("Finite diagnostics only. No continuum limit or gap has been tested.")
