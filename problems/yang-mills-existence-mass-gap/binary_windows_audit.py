#!/usr/bin/env python3
"""Independent finite controls for the binary-windows proof review.

All arithmetic is exact.  The transfer is a four-state comparison model.
The SU(2) computation uses a finite Taylor truncation and a scalar partition,
so it tests the conditional moment argument only.  No continuum input is
assumed in these controls.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


AXES = range(4)
H = ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1))


def geometry():
    def step(x, a):
        return tuple(t + (i == a) for i, t in enumerate(x))

    def link(x, a):
        if any(t < 0 or t + (i == a) > side[i] for i, t in enumerate(x)):
            return "exterior"
        if any(i != a and t in (0, side[i]) for i, t in enumerate(x)):
            return "boundary"
        return "interior"

    checked = inside = 0
    for side in ((1, 1, 1, 1), (2, 2, 2, 2), (3, 2, 2, 3)):
        for x in product(*(range(-1, n + 1) for n in side)):
            for a, b in combinations(AXES, 2):
                kinds = {link(x, a), link(x, b), link(step(x, a), b), link(step(x, b), a)}
                assert not {"interior", "exterior"} <= kinds
                checked += 1
                inside += "interior" in kinds
    assert inside
    # The columns of H provide integral orthogonal edge directions. Each
    # normal has nonzero dot product with every coordinate unit vector.
    assert all(sum(H[i][k] * H[j][k] for k in AXES) == 4 * (i == j)
               for i, j in product(AXES, repeat=2))
    assert all(H[i][k] != 0 for i, k in product(AXES, repeat=2))
    print(f"axis-parallel plaquettes {checked}, touching interiors {inside}, "
          "coordinate directions tangent to a rotated face 0")


def transfer():
    # Eigenvectors H[i]/2. Use integer arithmetic even before normalizing.
    eigen = (24, 12, 4, 0)
    n = 12
    marks = tuple(product(AXES, repeat=2))
    powers = [[[sum(H[k][x] * H[k][y] * eigen[k]**r for k in AXES) // 4
                for y in AXES] for x in AXES] for r in range(n + 1)]
    T = powers[1]
    assert min(map(min, T)) > 0
    for r in range(n):
        assert all(sum(powers[r][x][k]*T[k][y] for k in AXES) == powers[r+1][x][y]
                   for x, y in marks)
    Z = sum(z**n for z in eigen)
    # The observation sees an ORDERED pair at times (1, 2). The orientation
    # of the reflected pair is (-1, -2). With sigma=1, b=3, B has one step
    # of right padding. Store 4B on singleton indicator functions.
    B = {(i, j): [H[i][u]*T[u][v]*H[j][v]*eigen[j] for u, v in marks]
         for i, j in marks}
    laws = {}
    wrong = entries = 0
    for t in (0, 1, 2, 4):
        pair = [[T[v][u]*powers[2+t][u][x]*T[x][y]*powers[n-4-t][y][v]
                 for x, y in marks] for u, v in marks]
        assert sum(map(sum, pair)) == Z
        assert pair == [list(row) for row in zip(*pair)]
        for a, b in product(range(len(marks)), repeat=2):
            def spectral(reverse):
                return sum(B[i, j][a]*B[i, j][b] * (
                    eigen[j if reverse else i]**(2+t) *
                    eigen[i if reverse else j]**(n-6-t)) for i, j in marks)
            assert spectral(False) == 16 * pair[a][b]
            wrong += spectral(True) != 16 * pair[a][b]
            entries += 1
        laws[t] = pair
    assert wrong
    assert all(list(map(sum, M)) == list(map(sum, laws[0])) for M in laws.values())
    signs = set()
    events = 0
    for size in (1, 2, 3):
        for A in combinations(range(len(marks)), size):
            for d in (1, 2):
                p = [Q(sum(laws[t][a][b] for a in range(len(marks))
                           for b in range(len(marks)) if (a in A) != (b in A)), Z)
                     for t in (0, d, 2*d)]
                x, y = p[1]-p[0], p[2]-p[1]
                assert y <= x-2*x*x
                for q in (Q(0), Q(1, 7), Q(3, 4)):
                    assert y-q*x <= (1-q)**2/8
                    signs.add((y-q*x > 0)-(y-q*x < 0))
                events += 1
    assert {-1, 1} <= signs
    print(f"periodic ordered-pair entries {entries}, swapped-index failures {wrong}, "
          f"event and width combinations {events}")


def su2():
    # Haar SU(2) has X=|U_11|^2 uniform on [0,1], with two independent
    # uniform phases. After phase integration matrix degree <=6 leaves
    # polynomials of degree <=3 in X. Four cells each contain one sign flip.
    f = (1, -1) * 4
    table = (Q(9, 16), Q(-11, 16), Q(11, 16), Q(-9, 16))
    assert max(map(abs, table)) <= 2

    def integral(values, degree):
        n = len(values)
        k = degree + 1
        return sum(Q(v*((i+1)**k-i**k), k*n**k) for i, v in enumerate(values))

    for k in range(4):
        assert integral(f, k) == integral(table, k)
    assert integral(f, 4) != integral(table, 4) or integral(f, 5) != integral(table, 5)
    # Conditional independent outputs are crucial. Sharing the actual output
    # would instead compare two second moments, which differ even under Haar.
    assert integral([v*v for v in f], 0) == 1
    assert integral([v*v for v in table], 0) == Q(101, 256)

    def truncated(beta, a):
        # a=|Q_11|^2. Integrate the degree-six Taylor polynomial of
        # exp(beta Re Tr(U Q^-1)/2) in the phases before integrating X.
        p = [Q(0)]*4
        for r in range(4):
            for s in range(4-r):
                c = (Q(beta**2, 4)**(r+s) * a**r * (1-a)**s /
                     (factorial(r)*factorial(s))**2)
                for i in range(s+1):
                    p[r+i] += c*comb(s, i)*(-1)**i
        return p

    def weighted(values, p):
        return sum(c*integral(values, i) for i, c in enumerate(p))

    means = []
    for beta, a in product((0, 1, 2, 5), (Q(0), Q(1, 5), Q(1, 2), Q(2, 3), Q(1))):
        p = truncated(beta, a)
        z = weighted((1,), p)
        assert z == sum(Q(beta**2, 4)**r / (factorial(r)*factorial(r+1)) for r in range(4))
        masses = [weighted(tuple(int(i == j) for i in range(4)), p)/z for j in range(4)]
        assert sum(masses) == 1 and min(masses) > 0
        original = weighted(f, p)/z
        compressed = sum(m*v for m, v in zip(masses, table))
        assert compressed == original
        means.append((original, compressed, masses))
    lost = sum(x != 0 for x, _, _ in means)
    assert lost and all(f[2*i]+f[2*i+1] == 0 for i in range(4))
    for (x, tx, a), (y, ty, b) in product(means, repeat=2):
        assert x*y == tx*ty
        assert sum(i*j for i, j in zip(a, b)) <= max(b)
    print(f"SU(2) truncated kernels {len(means)}, conditional pairs {len(means)**2}, "
          f"means lost by naive cell averaging {lost}, shared-noise second moment 101/256")


if __name__ == "__main__":
    geometry()
    transfer()
    su2()
