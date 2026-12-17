#!/usr/bin/env python3
"""Finite controls for optimal local dimensions of the Wilson transfer.

All checks use integers and rational numbers.  The gauge transfer test
uses a 2+1 dimensional Z/2 torus to exercise the same finite transfer
identities by exact enumeration.  It does not model a continuum limit.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def su2_powers():
    # Compare maximal torus coefficients with a separate Clebsch-Gordan
    # recursion. Cover both the doublet and the SO(3) vector action.
    tests = 0
    for highest in (1, 2):
        torus, blocks = Counter({0: 1}), Counter({0: 1})
        active = set()
        for n in range(23):
            active.update(blocks)
            for j in range(highest*n+1):
                assert torus[j]-torus[j+2] == blocks[j]
                tests += 1
            assert sum((j+1)*v for j, v in blocks.items()) == (highest+1)**n
            assert sum((j+1)**2 for j in active) == sum(
                (j+1)**2 for j in range(0, highest*n+1, highest))
            if highest == 2:
                assert all(j % 2 == 0 for j in active)
            tc, bc = Counter(), Counter()
            for j, mult in torus.items():
                for k in range(-highest, highest+1, 2):
                    tc[j+k] += mult
            for j, mult in blocks.items():
                for k in range(abs(j-highest), j+highest+1, 2):
                    bc[k] += mult
            torus, blocks = tc, bc
    print(f"SU(2) and SO(3) torus inversion checks: {tests}")


def a2_orbits():
    # The A2 root lattice permits only highest weights with a=b mod 3.
    def orbit(pair):
        pool, seen = [pair], set()
        while pool:
            x, y = pool.pop()
            if (x, y) in seen:
                continue
            seen.add((x, y))
            pool.extend(((-x, x+y), (x+y, -y)))
        return seen

    def weight(x, y):
        return ((x+1)*(y+1)*(x+y+2)//2)**2

    total = 0
    for quotient in (False, True):
        freqs, expected = set(), 0
        for i, j in product(range(25), repeat=2):
            if quotient and (i-j) % 3:
                continue
            expected += weight(i, j)
            o = {(x-1, y-1) for x, y in orbit((i+1, j+1))}
            assert not freqs.intersection(o) and len(o) == 6
            assert all(weight(x, y) == weight(i, j) for x, y in o)
            if quotient:
                assert all((x-y) % 3 == 0 for x, y in o)
            freqs.update(o)
        assert sum(weight(x, y) for x, y in freqs) == 6*expected
        # Fibers along (1,1) have transverse coordinate x-y.
        fibers = Counter(x-y for x, y in freqs)
        for transverse, length in fibers.items():
            entries = [weight(x, y) for x, y in freqs if x-y == transverse]
            assert len(entries) == length
            # At least half the points avoid the three thick root walls.
            if length >= 12:
                good = sum(1 for x, y in freqs if x-y == transverse and
                           24*min(abs(x+1), abs(y+1), abs(x+y+2)) >= length)
                assert 2*good >= length
        total += len(freqs)
    print(f"SU(3) and PSU(3) regular shifted weights: {total}")


def sparse_extrapolation():
    # Gaussian integer pairs avoid floating-point arithmetic even for
    # coincident roots when sampling the same sequence on a coarser grid.
    def add(x, y):
        return (x[0]+y[0], x[1]+y[1])

    def mul(x, y):
        return (x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1])

    def inner(a, b):
        z = (0, 0)
        for x, y in zip(a, b):
            z = add(z, mul(x, y))
        return z

    def square(z):
        return z[0]**2+z[1]**2

    zero, one = (0, 0), (1, 0)
    units = (one, (0, 1), (-1, 0), (0, -1))
    tested = 0
    for n in range(1, 30):
        for seed in range(5):
            indices = [(seed*j*j+3*j+seed) % 4 for j in range(n)]
            roots = [units[k] for k in indices]
            coeff = [((j+seed) % 5-2, (j*j+seed) % 7-3) for j in range(n)]
            seq = [inner(coeff, [units[(i*k) % 4] for k in indices])
                   for i in range(3*n+1)]
            den = [one]
            rec = [one]+[zero]*(3*n)
            for root in roots:
                neg = mul((-1, 0), root)
                den = [add(x, mul(neg, y)) for x, y in
                       zip(den+[zero], [zero]+den)]
                for j in range(1, len(rec)):
                    rec[j] = add(rec[j], mul(root, rec[j-1]))
            assert max(map(square, rec)) <= comb(4*n, n)**2
            num = [inner(den, seq[j::-1]) for j in range(n)]
            for j in range(n, len(seq)):
                assert inner(num, rec[j::-1]) == seq[j]
                tested += 1
    print(f"Sparse extrapolations including repeated phases: {tested}")


def matmul(a, b):
    bt = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in bt] for row in a]


def traces(a, lengths):
    out = {}
    current = a
    for n in range(1, max(lengths)+1):
        if n in lengths:
            out[n] = sum(row[i] for i, row in enumerate(current))
        if n < max(lengths):
            current = matmul(current, a)
    return out


def rowsum_graph():
    # A 2x2 spatial torus with eight positive links.  The graph has
    # parallel unoriented links whose positive occurrences stay distinct.
    def vertex(x, y):
        return x % 2 + 2*(y % 2)

    def edge(x, y, k):
        return 2*vertex(x, y) + k

    stars, faces = [], []
    for x, y in product(range(2), repeat=2):
        stars.append(sum(1 << i for i in (edge(x, y, 0), edge(x, y, 1),
                                          edge(x-1, y, 0), edge(x, y-1, 1))))
        faces.append(sum(1 << i for i in (edge(x, y, 0), edge(x+1, y, 1),
                                          edge(x, y+1, 0), edge(x, y, 1))))
    gauge = {0}
    for s in stars:
        gauge.update([u ^ s for u in gauge])
    assert len(gauge) == 8
    reps = sorted({min(u ^ g for g in gauge) for u in range(256)})
    assert len(reps) == 32
    assert all((s & f).bit_count() % 2 == 0 for s, f in product(stars, faces))
    return gauge, reps, faces


def gauge_transfer():
    gauge, reps, faces = rowsum_graph()
    parity = [[(u & f).bit_count() % 2 for f in faces] for u in reps]
    pop = [[(x ^ g).bit_count() for g in gauge] for x in range(256)]

    def relative(k):
        arr = [k[0]**(8-n)*k[1]**n for n in range(9)]
        return [sum(arr[j] for j in indices) for indices in pop]

    def transfer(k, j, defect=None, mark=0):
        # Spatial full product times temporal product has the same
        # traces of powers as the symmetric transfer by cyclicity.
        cj = relative(j)
        d = [prod(mark if f == defect else k[p] for f, p in enumerate(row))
             for row in parity]
        return [[d[i]*cj[x ^ y] for y in reps] for i, x in enumerate(reps)]

    tested = 0
    for s, l, bump in ((64, 32, 1), (32, 8, 2), (80, 77, 1)):
        # The factors have a common harmless denominator s².  Gauges
        # and spatial Haar normalizations cancel in all trace ratios.
        k = (s*s, l*l)
        j = (s*s, (l+bump)**2)
        extra = j[1]-k[1]
        plus = (k[0]+extra, k[1]+extra)
        eta = Q(2*extra, k[0]+k[1])
        orders = (2, 3, 4, 5)
        z, zp, zmax = (traces(transfer(v, v), orders) for v in (k, j, plus))
        for n in orders:
            assert z[n] <= zp[n] <= zmax[n] <= (1+eta)**(12*n)*z[n]
            tested += 1
        for f in range(4):
            modified = traces(transfer(plus, j, defect=f, mark=extra), orders)
            for n in orders:
                assert modified[n] <= eta**n * zmax[n]
                tested += 1
    print(f"Gauge-quotient trace ratios and repeated spatial defects: {tested}")


def twirling():
    # Two disjoint positive links, one from each row. Arbitrary rank-one
    # projections need not preserve endpoint gauge symmetry.
    gauge, _, _ = rowsum_graph()
    links = (0, 4)
    vectors = ((Q(3, 5), Q(4, 5)), (Q(5, 13), Q(-12, 13)), (Q(1), Q(0)))
    reps = [min(u ^ g for g in gauge) for u in range(256)]
    tested = 0
    for q, r in product(vectors, repeat=2):
        a = [[x*y for x in q] for y in q]
        b = [[x*y for x in r] for y in r]

        def twirl(v):
            return [[(v[i][j]+v[1-i][1-j])/2 for j in range(2)] for i in range(2)]

        def value(v, w):
            out = 0
            for u in range(256):
                i, j = ((u >> t) & 1 for t in links)
                for k, l in product(range(2), repeat=2):
                    y = u ^ ((i ^ k) << links[0]) ^ ((j ^ l) << links[1])
                    out += v[i][k]*w[j][l]*(reps[u]-29)*(reps[y]-29)
            return out
        assert value(a, b) == value(twirl(a), twirl(b))
        tested += 1
    print(f"Independent endpoint averages of nonsymmetric projections: {tested}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to keep the assertions.")
    su2_powers()
    a2_orbits()
    sparse_extrapolation()
    gauge_transfer()
    twirling()
