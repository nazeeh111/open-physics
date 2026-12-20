#!/usr/bin/env python3
"""Exact finite controls for the binary comparison and its limitations.

The nonabelian circle is a finite-group test of the argument, not a
continuum gauge theory. No estimated probabilities or data files enter.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

G = list(permutations(range(3)))
size = (1, 3, 2)
eigen = (16, 4, 7)
classes = range(3)
char = ((1, 1, 1), (1, -1, 1), (2, 0, -1))
law = [Q(x, 6) for x in size]


def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    return tuple(p.index(i) for i in range(3))


def cl(p):
    return {3: 0, 1: 1, 0: 2}[sum(x == i for i, x in enumerate(p))]


def kernel(x, y):
    """Junction sum over one temporal link, with spatial weight 1."""
    return sum(2 ** (1 + char[2][cl(mul(x, mul(g, mul(inv(y), inv(g)))))])
               for g in G)


def multiply(a, b):
    return [[sum(x*z for x, z in zip(row, col, strict=True)) for col in zip(*b)]
            for row in a]


def pair(a, b):
    return sum(w*x*y for w, x, y in zip(law, a, b, strict=True))


def power_table():
    assert any(mul(x, y) != mul(y, x) for x in G for y in G)
    transfer = [[None]*3 for _ in classes]
    for x in G:
        for y in G:
            i, j = cl(x), cl(y)
            val = Q(kernel(x, y) * size[j], 6)
            assert transfer[i][j] in (None, val)
            transfer[i][j] = val
    assert all(law[i]*transfer[i][j] == law[j]*transfer[j][i]
               for i, j in product(classes, repeat=2))
    for a, row in enumerate(char):
        assert all(pair(row, t) == int(a == b) for b, t in enumerate(char))
        assert all(sum(x*y for x, y in zip(r, row, strict=True)) == row[i]*eigen[a]
                   for i, r in enumerate(transfer))
    matrices = [[[int(i == j) for j in classes] for i in classes], transfer]
    for _ in range(19):
        matrices.append(multiply(matrices[-1], transfer))
    return matrices


T = power_table()
events = list(product([0, 1], repeat=3))


def partition(n):
    z = sum(T[n][u][u] for u in classes)
    assert z == sum(x**n for x in eigen)
    return z


def prob(n, s):
    """Two slices at separation s on the n-cycle."""
    return [[T[s][u][v]*T[n-s][v][u]/partition(n) for v in classes] for u in classes]


def c(joint, f):
    return sum(joint[u][v]*f[u]*f[v] for u, v in product(classes, repeat=2))


def cross(n, s, f):
    """Independent spectral formula, including both signs of the slope."""
    z = partition(n)
    return sum(pair(char[i], [f[u]*char[j][u] for u in classes])**2 *
               Q(eigen[i]**s*eigen[j]**(n-s), z)
               for i, j in product(classes, repeat=2))


def form(xs, q):
    a, b, k = xs
    return k - (1+q)*b + q*a


def periodic():
    tests = down = up = negative_times = 0
    for n in (12, 14, 16, 18, 20):
        for r, d in product((1, 2, 3), (1, 2, 3)):
            if 2*(r+d) >= n:
                continue
            lag = [2*r+i*d for i in classes]
            joint = [prob(n, s) for s in lag]
            for event in events:
                p = [sum(J[i][j] for i, j in product(classes, repeat=2)
                         if event[i] != event[j]) for J in joint]
                corr = [cross(n, s, event) for s in lag]
                assert [c(law2, event) for law2 in joint] == corr
                x, y = p[1]-p[0], p[2]-p[1]
                assert y <= x-2*x*x
                negative_times += int(y < 0)
                for q in (Q(0), Q(1, 7), Q(2, 5), Q(9, 10), Q(1)):
                    D = form(p, q)
                    assert D == -2*form(corr, q) == y-q*x
                    assert D <= (1-q)**2/8
                    down += int(D < 0)
                    up += int(D > 0)
                    tests += 1
    assert min(up, down, negative_times) > 0
    print("periodic nonabelian tests, positive, negative, decreasing second increment",
          tests, up, down, negative_times)


def project():
    """Integrate each mark against its exact two-neighbor bridge.

    The left and right endpoints are s-2 steps apart across one gap
    and n-s-2 steps apart across the other. There are four boundary
    variables. Direct enumeration uses the two separate arcs.
    """
    tests = bad = 0
    for n in (12, 16):
        for f in events:
            A = {(i, j): sum(T[1][i][u]*f[u]*T[1][u][j] for u in classes)/T[2][i][j]
                 for i, j in product(classes, repeat=2)}
            for s in (4, 5, 6, 7, 8):
                z = partition(n)
                y = y_bad = mass = 0
                for i, j, k, l in product(classes, repeat=4):
                    w = T[2][i][j]*T[s-2][j][k]*T[2][k][l]*T[n-s-2][l][i]/z
                    mass += w
                    y += w*A[i, j]*A[k, l]
                    y_bad += w*sum(law[u]*f[u] for u in classes)**2
                assert mass == 1 and y == cross(n, s, f)
                bad += int(y_bad != y)
                tests += 1
    assert bad
    print("projected pairs, failures of unconditioned substitution", tests, bad)


def shared():
    tested = diagonal = failure = 0
    joints = [prob(16, s) for s in (4, 6, 8)]
    for triple in product(range(5), repeat=3):
        f = [Q(x-2, 2) for x in triple]
        a = [(1+x)/2 for x in f]
        bits = {u: prod(p if x else 1-p for x, p in zip(u, a, strict=True)) for u in events}
        assert sum(bits.values()) == 1
        avg = [sum(w*c(J, u) for u, w in bits.items()) for J in joints]
        corr = [c(J, a) for J in joints]
        diag = [sum(J[i][i]*a[i]*(1-a[i]) for i in classes) for J in joints]
        assert all(x-y == z for x, y, z in zip(avg, corr, diag, strict=True))
        for q in (Q(1, 9), Q(1, 2), Q(3, 4)):
            eta = max(-2*form([c(J, u) for J in joints], q) for u in events)
            cost = sum(joints[2][i][i]+q*joints[0][i][i] for i in classes)
            ff = form([c(J, f) for J in joints], q)
            assert ff == 4*form(corr, q)
            assert ff >= -2*eta-cost
            diagonal += int(form(avg, q) != form(corr, q))
            failure += int(ff < -2*eta)
            tested += 1
    assert diagonal > 0
    # A two-cell family with an interior minimizer on the cube is
    # impossible after constant cancellation. Here is a three-cell
    # counterexample to dropping the collision error in the general lemma.
    v = (1, -1, 0)
    u = (1, 1, -2)
    J = [[Q(1, 9) for _ in classes] for _ in classes]
    K = [[J[i][j]+Q(u[i]*u[j]-v[i]*v[j], 72) for j in classes] for i in classes]
    assert min(min(row) for row in K) > 0
    assert [sum(row) for row in K] == [sum(row) for row in J]
    assert min(c(K, b)-c(J, b) for b in events) == 0
    assert c(K, v)-c(J, v) < 0
    print("shared labels, nonzero signed corrections, periodic failures without correction",
          tested, diagonal, failure)
    print("general symmetric three-cell obstruction", c(K, v)-c(J, v))


def low_energy():
    # A periodic comparison can involve nonvacuum differences. At zero
    # temperature even a family of individual strict inequalities can
    # have no common relative improvement.
    for i in range(2, 52):
        z = 1-Q(1, i)
        w = Q(1, 4)
        x, y = 2*w*(1-z), 2*w*z*(1-z)
        assert 0 < y < x
        assert y == x-2*x*x
        assert y/x == z
        q = 2*z-1
        assert y-q*x == (1-q)**2/8
    # Even the strict sign of a spectral form on individual basis vectors
    # need not control the form on the linear span.
    q, z0, z1 = Q(1, 2), Q(3, 4), Q(1, 4)
    def sign(a, b):
        return a*a*(1-z0)*(q-z0)+b*b*(1-z1)*(q-z1)
    assert sign(1, 1) > 0 and sign(1, -1) > 0 and sign(2, 0) < 0
    print("sharp quadratic inequalities", 50, "and a cancellation test")


if __name__ == "__main__":
    periodic()
    project()
    shared()
    low_energy()
