#!/usr/bin/env python3
"""Finite controls for Adaptive Wilson loops and a threshold for conditional expectations.

All arithmetic in the sandwich, tree and code checks is exact.  The actual
U(1) conditional example uses a positive Bessel series. No external packages.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y))


def scale(a, x):
    return tuple(a*v for v in x)


def matrix(i, bit, h):
    # Fixed, noncommuting unitary factors and both orientations.
    a,b = h
    if not bit:
        return (a,b)
    if i % 3 == 0:
        return (-b,a)
    if i % 3 == 1:
        return (b,a)
    return (b,-a)


def noise(i, x, f):
    # State probabilities (i+2, 1)/(i+3) with Metropolis proposal flip.
    rate = F(1,4) if x[i] else F(1,4*(i+2))
    y = x[:i]+(1-x[i],)+x[i+1:]
    return plus(scale(1-rate, f[x]),scale(rate, f[y]))


def sandwich():
    m = 5
    states = list(product((0,1), repeat=m))
    def apply(i, f):
        return {x: matrix(i,x[i],f[x]) for x in states}
    def average(i, f):
        return {x: noise(i,x,f) for x in states}
    def contract(i,f):
        return average(i,apply(i,average(i,f)))
    def test(f):
        y = f
        for i in range(m):
            y = average(i,y)
        for i in reversed(range(m)):
            y = apply(i,y)
        for i in range(m):
            y = average(i,y)
        z = wrong = f
        for i in reversed(range(m)):
            z = contract(i,z)
        for i in range(m):
            wrong = contract(i,wrong)
        assert y == z
        return (y != wrong)
    mismatch = 0
    for x in states:
        for j in range(2):
            f = {y: tuple(F(int(x==y and j==k)) for k in range(2)) for y in states}
            mismatch += int(test(f))
    assert mismatch > 0
    return 2*len(states), mismatch


def amplitude(choices, level, x):
    # Values and derivatives in a scalar direction on a nontrivial tree.
    s = sum((1+i)*z for i,z in enumerate(choices))
    deriv = F(1+s, 20+10*level*level)
    return F(1,3)+x*deriv, deriv


def tree():
    count = 0
    for depth, x in product(range(1,9), (F(-1),F(1,2),F(1))):
        layer = {(): (F(1),F(0))}
        tree_cost = F(0)
        for k in range(depth):
            next_layer = {}
            for choices, (r,rd) in layer.items():
                q, qd = amplitude(choices,k,x)
                assert 0 < q < 1
                tree_cost += r*qd**2/(4*q*(1-q))
                for b,s,d in ((0,q,qd),(1,1-q,-qd)):
                    next_layer[choices+(b,)] = r*s, rd*s + r*d
            layer = next_layer
        assert sum(r for r,_ in layer.values()) == 1
        assert sum(rd for _,rd in layer.values()) == 0
        assert sum(rd**2/(4*r) for r,rd in layer.values()) == tree_cost
        count += 1
    return count


def coefficient(n, x):
    # Modified Bessel function, evaluated at x>0 by its convergent series.
    term = 1.
    for i in range(n):
        term *= x/(2*(i+1))
    s = term
    for k in range(1,1000):
        term *= x*x/(4*k*(k+n))
        s += term
        if term <= 1.e-17*s:
            return s
    raise RuntimeError("Positive series did not converge")


def actual_u1():
    # On a 2D torus with four rows, condition all variables except horizontal
    # links of rows 0 and 2 to identity.  These two disjoint full loops have
    # independent increments with density proportional to exp(2 beta cos).
    count = 0
    for beta in [1., 2., 4., 8., 16., 32.]:
        t = 2*beta
        a = coefficient(1,t)/coefficient(0,t)
        b = coefficient(2,t)/coefficient(0,t)
        assert 0 < b < a < 1
        eps = 0.25
        for c in [4, 16, 32, 64]:
            m = int(c*beta)
            mean = a**m
            variance = (1+b**m)/2-mean**2
            sine_sq = (1-b**m)/2
            assert sine_sq >= 0.3
            for B in [-1., 1.]:
                # Direct adaptive expectation and its target h_rho eps B/2.
                adaptive = mean + eps*B*variance/2
                error = abs(adaptive - eps*B/4)
                assert error <= (1+eps)*a**m
                if c == 64:
                    assert error < 1.e-6
                # Derivative bound on p_i^(1/2) uses p_i in [1/4,3/4].
                assert 2*eps**2*m*sine_sq/48 >= eps**2*m/80
                count += 1
    return count


def binary_control():
    count = 0
    q = F(1,64)
    for n in range(3,11):
        for d in range(2, min(5,n+1)):
            words = []
            for u in range(2**n):
                if all(bin(u^v).count("1") >= d for v in words):
                    words.append(u)
            z = sum(q**bin(x^y).count("1") for x in words for y in words)
            assert z >= len(words)**2 * ((1+q)/2)**n
            count += 1
    # A rate check at fixed beta and a diagonal choice of increasing n.
    for beta in (1., 2., 3., 4.):
        delta = exp(-6*beta)/20
        h = -delta*log(delta)-(1-delta)*log(1-delta)
        gap = log(1+exp(-4*beta))-h
        n = int(delta**(-3))
        assert gap>0 and n*gap > 100
        assert 1/(n*delta**2) <= 2*delta
    return count



def spatial_routes():
    """All possible heights at the leaf intervals, including transitions at corners."""
    checks = supports = 0

    def move(x, d, h=1):
        return tuple(i+h*j for i,j in zip(x,d))

    def edge(x,y):
        return tuple(sorted((x,y)))

    z = (0,0,1)
    for n in (1,2,4):
        sides = [((0,0,0),(1,0,0)), ((n,0,0),(0,1,0)),
                 ((n,n,0),(-1,0,0)), ((0,n,0),(0,-1,0))]
        base = [(move(x,d,i),move(x,d,i+1)) for x,d in sides for i in range(n)]
        candidates = {edge(move(x,z,h),move(y,z,h)) for x,y in base for h in (0,1)}
        assert len(candidates)==8*n
        u = 1
        while u <= n:
            # The vertical sheets in the score mean contain every candidate link
            # along the interval, but at most O(u) candidate links in total.
            for o,d in sides:
                inward = (-d[1],d[0],0)
                for l in range(0,n,u):
                    x = move(o,d,l)
                    score = set()
                    for i,j,k in product(range(u),repeat=3):
                        y = move(move(move(x,d,i),inward,j),z,k)
                        for a in (y,move(y,z)):
                            score.add(edge(a,move(a,d)))
                    live = {edge(move(move(x,d,i),z,h),move(move(x,d,i+1),z,h))
                            for i in range(u) for h in (0,1)}
                    assert live <= score
                    assert len(score & candidates) <= 8*u
                    supports += 1
            for heights in product((0,1),repeat=4*n//u):
                horizontals = [edge(move(x,z,heights[j//u]),move(y,z,heights[j//u]))
                               for j,(x,y) in enumerate(base)]
                assert len(set(horizontals)) == 4*n
                # Distinct initial x layers on the first side forbid a shared face.
                assert len({e[0][0] for e in horizontals[:n]}) == n
                # Vertical joins, also at closure and at each corner.
                for j,h in enumerate(heights):
                    x,y = base[(j+1)*u-1]
                    z0,_ = base[((j+1)*u)%(4*n)]
                    assert y == z0
                    g = heights[(j+1)%len(heights)]
                    if h != g:
                        assert edge(move(y,z,h),move(y,z,g)) not in candidates
                checks += 1
            u *= 2
    return checks, supports


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    print("Sandwich basis inputs and reversed-order failures", sandwich())
    print("Fisher chain identities", tree())
    print("Two-height route and cube tests", spatial_routes())
    print("U(1) conditional moment checks", actual_u1())
    print("Finite weighted code checks", binary_control())
