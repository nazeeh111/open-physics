#!/usr/bin/env python3
"""Finite checks for Low Wilson transfer levels from a common initial state.

Run with python3 -IB -S diagonal_columns_check.py. The first test is exact in
a factor of an abelian finite gauge model. It exercises the two closures,
not the continuum hypotheses of the paper.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def diagonal_transfer():
    # The y-loop of Z/2 Wilson on a 4 x 4 x 1 x 1 torus is an Ising
    # factor on (t,x). At beta=log(2) multiply each bond weight by 4
    # for an exact integral comparison with the same edge count.
    n = 4
    states = list(product((-1,1), repeat=n))
    idx = {x:i for i,x in enumerate(states)}
    order = [idx[x[2:]+x[:2]] for x in states]

    def bond(a,b):
        return 4 if a == b else 1

    def strip(x,y):
        return prod(bond(x[i],y[i])*bond(x[i],y[i-1]) for i in range(n))

    B = [[strip(x,y) for y in states] for x in states]
    # Insertions on even layers only.
    D = [[sum(a*b for a,b in zip(x,y)) for y in B] for x in B]
    tests = [((),()), ((0,),(1,)), ((1,3),(0,3)), ((0,2),(2,3))]

    def trace(twisted):
        out = []
        for lower,upper in tests:
            out.append(sum(prod(x[a] for a in lower)*prod(y[b] for b in upper)*
                           D[i][j]*D[j][order[i] if twisted else i]
                           for i,x in enumerate(states) for j,y in enumerate(states)))
        return out

    def enumerate_torus(t_size,x_size,shift):
        def site(t,x):
            q,r = divmod(t,t_size)
            return r*x_size+(x-q*shift)%x_size

        bonds = [(site(t,x),site(t+dt,x+dx))
                 for t in range(t_size) for x in range(x_size)
                 for dt,dx in ((0,1),(1,0))]
        occurrences = []
        for lower,upper in tests:
            # m=2i on either layer n=0,2. Then t=n/2−i, x=n/2+i.
            occurrences.append([site(-a,a) for a in lower]+
                               [site(1-b,1+b) for b in upper])
        out = [0]*len(tests)
        for row in product((-1,1), repeat=t_size*x_size):
            equal = sum(row[i] == row[j] for i,j in bonds)
            score = 4**equal
            for i,sites in enumerate(occurrences):
                out[i] += score*prod(row[j] for j in sites)
        return out

    actual = trace(True)
    straight = trace(False)
    assert actual == enumerate_torus(4,4,0)
    assert straight == enumerate_torus(2,8,2)
    assert straight[0] != actual[0]
    assert straight[0] > actual[0] > 0
    print("twisted and straight diagonal integrals",actual[0], straight[0])
    print("eight exact closure comparisons on 131072 Ising configurations")


def occupied_slabs():
    count = 0
    for M in (1,2,5,9):
        k = 8*M+1
        for circumference in (Q(1,2),Q(2)):
            p = int(2*circumference*k)-1
            for N in range(400*k*k,400*k*k+160,4):
                w = (N+2*k-1)//(2*k)
                assert w < circumference*N/p
                assert 0 <= k*w-N//2 < k
                assert circumference*N-M*w >= N//4
                assert M*(1-p*(w-4*k)/(circumference*N)) < 1
                count += 1
    print(count, "integral slab and free-heat assignments")


def partitions(items):
    if not items:
        yield ()
        return
    for rest in partitions(items[1:]):
        yield ((items[0],),)+rest
        for i,block in enumerate(rest):
            yield rest[:i]+((items[0],)+block,)+rest[i+1:]


def component_budget():
    tests = 0
    s = 2
    # Labels 0..3 belong to slot 0 and 4..7 to slot 1. Every set
    # partition with nonsingleton components is tested at every activation.
    for blocks in partitions(tuple(range(4*s))):
        if min(map(len,blocks)) < 2:
            continue
        large = {a for row in blocks if len(row) >= 4 for a in row}
        for active in ((), (0,), (1,), (0,1)):
            if all(4*j+t in large for j in active for t in range(4)):
                assert 4*s-len(blocks) >= 2*s+len(active)
                tests += 1
    assert tests > 0
    print(tests, "admissible component and activation pairs")


def antipodal_exchange():
    # Two blocks at 0 and P/2. A matched pair has signed frequencies
    # +1,-1 and the same x coordinate. Its ordinary sum is zero.
    P = 10000
    times = [1, -1, P//2+1, P//2-1, 1, -1, P//2+1, P//2-1]
    weights = [1,-1,-1,1,2,-2,-2,2]
    assert sum(weights) == 0
    tests = 0
    for offsets in product((1000,3200,6300,9100), repeat=4):
        x = [0,offsets[0],0,offsets[1],offsets[2],offsets[3],offsets[2],offsets[3]]
        for i in (0,2):
            assert min((x[j]-x[i]) % (P//2) for j in (1,3,4,5,6,7)) > 200
        selected = []
        for cut in (-100,100):
            halves = []
            for sign in (1,-1):
                halves.append({i for i in range(8)
                               if (x[i]+sign*times[i]-cut)%P < P//2})
            assert halves[0] == halves[1]
            selected.append(halves[0])
        assert selected[0]^selected[1] == {0,2}
        totals = [sum(weights[i] for i in half) for half in selected]
        assert abs(totals[0]-totals[1]) == 2
        assert max(map(abs,totals)) >= 1
        tests += 1
    print(tests, "exact paired antipode exchanges")


def convolution():
    # Direct positive sums of integer differences with exactly zero total.
    # Use a rational input z(n)=u(n)^(s−1) for exact Young bounds.
    tests = 0
    for s in range(2,7):
        for L in (2,4,7):
            for B in (1,2,5,10):
                u = {n:Q(B,L)+Q(1,1+abs(n)) for n in range(-L,L+1)}
                z = {n:x**(s-1) for n,x in u.items()}
                target = sum(x**s for x in u.values())**(s-1)
                partial = {0:Q(1)}
                for _ in range(s):
                    out = {}
                    for i,a in partial.items():
                        for j,b in z.items():
                            out[i+j] = out.get(i+j,0)+a*b
                    partial = out
                assert partial[0] <= target
                tests += 1
    print(tests, "exact zero-sum convolution bounds")


def columns():
    # Compare the diagonal trace contribution with its Hilbert–Schmidt
    # expansion before discarding the other Gibbs columns.
    count = 0
    for N in (12,16,20):
        for w in (1,2):
            a = N//2-2*w
            lambdas = [Q(1),Q(3,4),Q(1,2),Q(1,3)]
            Z = sum(x**N for x in lambdas)
            cols = list(range(len(lambdas)))
            def mark(p,i,j):
                return Q(((3*p+1)*(i+1)+j*(p+4))%11-5,8)
            for p,q in product(range(5),repeat=2):
                D = [[sum(mark(p,t,i)*mark(q,t,j) for t in cols) for j in cols] for i in cols]
                direct = sum(lambdas[i]**N*(D[i][i]/lambdas[i]**(2*w))**2 for i in cols)/Z
                trace = sum((lambdas[i]*lambdas[j])**a*D[i][j]**2 for i,j in product(cols,repeat=2))/Z
                diagonal = sum(lambdas[i]**(2*a)*D[i][i]**2 for i in cols)/Z
                assert diagonal == direct <= trace
                count += 1
    print(count, "exact Gibbs column comparisons")


def two_walls():
    # Work in integer grid units, searching both walls away from all
    # moved/fixed coincidences, and choose a common cell origin.
    from math import cos, cosh
    tests = 0
    step = 128
    r = 1024*step
    L = 40*r
    for m in range(4,9):
        for k in (1,2,3):
            left = [(j*j*k*19) % L for j in range(m)]
            right = [(r + j*k*step*4) % L for j in range(m)]
            for direction in (-1,1):
                def dist(t):
                    return min(t % L, (-t) % L)

                wall = next(direction*d for d in range(r,2*r+1,step)
                            if all(dist(x+direction*d-y) >= 3*step
                                   for x in left for y in right))
                points = right+[x+wall for x in left]
                origin = next(a for a in range(step)
                              if all(2 <= (x-a)%step <= step-2 for x in points))
                cells = [((x-origin)%L)//step for x in points]
                assert not set(cells[:m]) & set(cells[m:])
                # The wall barrier majorizes one at both horizontal edges.
                assert 2*cos(wall/(3*r)) > 1
                for factor in (12,24,48,96,192,384):
                    assert cosh(1/6)/cosh(factor/6) < 3*2**(-factor/6)
                    tests += 1
    print(tests, "two-wall separation and damping comparisons")


def calibrated_heat():
    # Exact dyadic heats in units of log 2. Includes negative and zero
    # energy differences. The test uses the same weights at all times.
    tests = 0
    for t in range(1,7):
        for T in (t+1,t+8,t+20):
            for a,b in ((1,2),(1,3),(2,7)):
                for delta in range(-5,10):
                    direct = Q(2)**(-t*delta)
                    if delta < a:
                        assert direct <= Q(2)**((T-t)*a-T*delta)
                    elif delta < b:
                        assert direct <= 1
                    else:
                        assert direct <= Q(2)**(-t*b)
                    tests += 1
    for s in range(2,9):
        for g,delta in ((4,0),(4,1),(12,5)):
            cutoff = (Q(g,2)-delta)/s
            for j in range(16):
                m = cutoff*Q(j,16)
                b = (s*m+s*cutoff)/2
                assert s*m < b and 2*(b+delta) < g
                tests += 1
    print(tests, "signed heat and strict threshold comparisons")


if __name__ == "__main__":
    diagonal_transfer()
    occupied_slabs()
    component_budget()
    antipodal_exchange()
    convolution()
    columns()
    two_walls()
    calibrated_heat()
