#!/usr/bin/env python3
"""Finite checks for The mass threshold from stationary Wilson measurements at fixed momentum.

Run with python3 -IB -S stationary_band_check.py. There are no external dependencies.
The last check uses a finite gauge group to exercise normalization and spectral filtering.
It does not test any continuum limit.
"""
import cmath
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, cos, dist, exp, factorial, pi, sin, sqrt


def sample_slots():
    tests = 0
    for ell in range(2, 27):
        # Exchangeable Bernoulli sites with four possible occupation numbers.
        for support in ((0, 1, ell//2, ell), (0, ell//3, ell-1, ell)):
            for weights in ((1, 2, 4, 8), (8, 5, 1, 1), (1, 1, 1, 1)):
                w = [Q(a, sum(weights)) for a in weights]
                mean = sum(a*Q(b, ell) for a, b in zip(w, support))
                for s in range(2, min(8, ell)+1):
                    replace = sum(a*Q(b, ell)**s for a, b in zip(w, support))
                    distinct = sum(a*Q(comb(b, s), comb(ell, s)) for a, b in zip(w, support))
                    collision = 1-Q(comb(ell, s)*factorial(s), ell**s)
                    assert mean**s <= replace
                    assert mean**s-collision <= distinct <= replace
                    assert collision <= Q(comb(s, 2), ell)
                    tests += 1
    print(tests, "exact occupancy laws, including odd orders")


def norm(x):
    return sqrt(sum(a*a for a in x))


def unit(x):
    r = norm(x)
    return tuple(a/r for a in x)


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return (b*f-c*e, c*d-a*f, a*e-b*d)


def polygon(s, q):
    # Change coordinates in the plane perpendicular to q, or in a generic plane for q=0.
    n = unit(q) if norm(q) else unit((1, 1, 1))
    u = unit(cross(n, (2, 3, 5)))
    v = cross(n, u)
    result = []
    for j in range(s):
        angle = .14727 + 2*pi*j/s
        result.append(tuple(a/s + 1.77*(b*cos(angle)+c*sin(angle)) for a,b,c in zip(q,u,v)))
    return result


def total(v):
    return tuple(map(sum, zip(*v)))


def symmetries():
    return product(permutations(range(3)), product((-1, 1), repeat=3))


def transform(x, perm, signs):
    return tuple(signs[a]*x[perm[a]] for a in range(3))


def balanced(v, w):
    # A scalar perfect matching exists iff every signed multiplicity agrees with its opposite.
    for k in range(3):
        labels = [x[k] for x in v] + [-y[k] for y in w]
        if any(labels.count(a) != labels.count(-a) for a in labels):
            return False
    return True


def perturb(s, q):
    # Offsets exceed the slot count, so the compensating last slopes
    # lie strictly outside the first s-1 slopes, with no absolute ties.
    L = 10**7
    for offset in range(1, 200):
        start = polygon(s, q)[:-1]
        before = [tuple(round(L*t)+offset*(100+3*i+k) for k,t in enumerate(x))
                  for i,x in enumerate(start)]
        last = tuple(a*L-b for a,b in zip(q,total(before)))
        values = before+[last]
        mags = {abs(a) for x in values for a in x}
        if 0 not in mags and len(mags) == 3*s:
            assert total(values) == tuple(L*a for a in q)
            return values
    raise AssertionError((s,q))


def exact_momentum():
    tests = fixed = 0
    error = 0.0
    for q in ((0,0,0),(0,0,4),(3,3,0),(-1,1,1),(1,2,-3)):
        for s in range(2,10):
            pts = polygon(s, q)
            error = max(error, dist(total(pts), q))
            radius_sq = 1.77**2 + norm(q)**2/s**2
            assert min(abs(a) for p in pts for a in p) > 1e-10
            error = max(error, *(abs(norm(p)**2-radius_sq) for p in pts))
            if s < 3:
                continue
            slots = perturb(s,q)
            for perm, signs in symmetries():
                w = [transform(x,perm,signs) for x in slots]
                identity = perm == (0,1,2) and signs == (1,1,1)
                assert balanced(slots, w) == identity
                tests += 1
                fixed += transform(q,perm,signs) == q
    assert error < 1e-11
    # At s=2, q=0 inversion always preserves the unordered list.
    pair = [(1,2,3),(-1,-2,-3)]
    assert balanced(pair,pair[::-1])
    print(tests, "signed actions,", fixed, "stabilizers, plus s=2 inversion obstruction")
    print("maximum polygon error %.3g" % error)


def one_axis_tuples(n, s, q):
    for base in product(range(-n,n+1), repeat=s-1):
        last = q-sum(base)
        if abs(last) <= n:
            yield base+(last,)


def fibers():
    # The other two axes and the remaining s-2 components are fixed.
    # Verify both the codimension-one count and the near-permutation bound.
    tests = 0
    for n in (2, 4, 8):
        for s in range(2, 6):
            for q in (-n,0,n+1):
                lists = list(one_axis_tuples(n,s,q))
                for j in range(s-1):
                    k = s-1
                    groups = {}
                    for x in lists:
                        key = x[:j]+x[j+1:k]
                        groups.setdefault(key, []).append(x)
                    assert len(groups) <= (2*n+1)**(s-2)
                    for rows in groups.values():
                        assert len({x[j]+x[k] for x in rows}) == 1
                        for a in (0, 1, n//2):
                            assert sum(abs(x[j]-x[k]) <= a for x in rows) <= a+1
                        for width in (1, 2, 5):
                            bins = {}
                            for x in rows:
                                bins.setdefault(x[j]//width, []).append(x)
                            for block in bins.values():
                                first = block[0]
                                for x in block:
                                    assert x[k]-first[k] == first[j]-x[j]
                                    assert abs(first[j]-x[j]) < width
                                    tests += 1
    print(tests, "exact scalar fiber and resonance checks")


def derivative_cut():
    # On a circle of odd or even period find a preliminary cut with a vacant antipode.
    # Clearing reflected copies is an additional restriction on the cut.
    count = 0
    for n in (181, 192, 325):
        def separation(a,b):
            return min((a-b)%n,(b-a)%n)
        for labels in ((0,n//2,4,8),(1,2,n//2,n//2+8),
                       (0,3,9,18,n//2,n//2-4), (0,n-2,4,18,n//2+2)):
            for x in labels:
                def clear(a):
                    return all(min(separation(y,a), separation(y,a+n/2),
                                   separation(2*a-y,x+n/2)) >= n/(30*len(labels))
                               for y in labels)
                safe = [a for a in range(n) if clear(a)]
                assert len(safe) >= n//2
                for a in safe:
                    # If x lies on the other side, interchange the two halves.
                    left = a if (x-a)%n < n/2 else a+n/2
                    retained = [y for y in labels if (y-left)%n < n/2]
                    mirrors = [(2*left-y)%n for y in retained]
                    assert min(separation(z,x+n/2) for z in retained+mirrors) >= n/(30*len(labels))
                    count += 1
    print(count, "preliminary reflection diameters, including antipodal labels")


def heat_losses():
    count = 0
    for t in (1/8, 1, 5):
        for T in (6, 24, 60):
            for a in (1/64, 1/16, 1/4):
                for g in (1, 2, 44):
                    for b in range(600):
                        x = b/12
                        loss = exp(-t*x)-exp(-T*x)
                        bound = T*a if x < a else (1 if x < g else exp(-t*g))
                        assert 0 <= loss <= bound+1e-14
                        count += 1
    print(count, "heat differences at and across projection endpoints")


def projected_regression():
    # Real Z/2 Wilson law on 3 x 1 x 1. The links y,z are spatial loops.
    # First fix all x links but the winding. Summing four gauge images
    # is the full projector apart from an overall normalization.
    n = 3
    states = list(product((-1,1), repeat=2*n+1))
    size = len(states)
    def unpack(state):
        w = state[-1]
        return (1,1,w),state[:n],state[n:2*n]
    def rep(state):
        x,y,z = unpack(state)
        return x+y+z
    def orbit(state):
        x,y,z = unpack(state)
        for a,b in product((-1,1), repeat=2):
            g = (1,a,b)
            yield tuple(x[i]*g[i]*g[(i+1)%n] for i in range(n))+y+z
    def plaquettes(row):
        return [row[i]*row[(i+1)%n] for i in range(n)]
    def magnetic(state):
        _,y,z = unpack(state)
        return 2**(-sum(x < 0 for x in plaquettes(y)+plaquettes(z)))
    def translate(state):
        _,y,z = unpack(state)
        return y[1:]+y[:1]+z[1:]+z[:1]+state[-1:]
    def electric(x,y):
        # At beta=log(2), the cost of one temporal mismatch is exp(-2 beta)=1/4.
        return 4**(-sum(a != b for a,b in zip(x,y)))

    reps = list(map(rep,states))
    orbits = [list(orbit(s)) for s in states]
    assert len({x for o in orbits for x in o}) == 2**(3*n)
    mag = list(map(magnetic,states))
    translate_id = [states.index(translate(s)) for s in states]
    T = [[mag[i]*mag[j]*sum(electric(v,w) for w in o)
          for j,o in enumerate(orbits)] for i,v in enumerate(reps)]
    for i in range(size):
        for j in range(size):
            assert T[i][j] == T[j][i] == T[translate_id[i]][translate_id[j]]
            if (i+2*j)%11 == 0:
                assert T[i][j] == mag[i]*mag[j]*sum(
                    electric(orbits[i][3],w) for w in orbits[j])

    def act(A,v):
        return [sum(a*b for a,b in zip(row,v)) for row in A]
    def inner(v,w):
        return sum(a.conjugate()*b for a,b in zip(v,w))
    def multiply(u,v):
        return [a*b for a,b in zip(u,v)]
    def advance(v,t):
        for _ in range(t):
            v = act(P,v)
        return v

    v = [size**(-.5)]*size
    for _ in range(80):
        Tv = act(T,v)
        length = norm(Tv)
        v = [x/length for x in Tv]
    assert min(v) > 0
    P = [[x/length for x in row] for row in T]
    err = dist(v,act(P,v))
    assert err < 1e-12

    def Fourier(slot,k):
        result = []
        for s in states:
            mark = plaquettes(unpack(s)[slot])
            result.append(sum(a*cmath.exp(-2j*pi*k*x/n)
                              for x,a in enumerate(mark))/sqrt(n))
        return result

    # Reflection pairs at distinct times, two exact unit frequencies.
    a = Fourier(1,1)
    b = Fourier(2,1)
    vec = advance(multiply(a,advance(multiply(b,v),1)),1)
    sq = inner(vec,vec).real
    assert sq > 0
    phase = cmath.exp(2j*pi*2/n)
    charerr = max(abs(vec[j]-phase*vec[i]) for i,j in enumerate(translate_id))/sqrt(sq)
    assert charerr < 1e-11
    heats = [inner(vec, advance(vec,t)) for t in range(6)]
    assert all(abs(z.imag) < 1e-12*sq and z.real >= 0 for z in heats)
    assert all(z.real >= w.real for z,w in zip(heats,heats[1:]))
    for t in range(1,5):
        assert heats[t].real**2 <= heats[t-1].real*heats[t+1].real + 1e-12*sq**2

    # For a single marked slice compare the stationary correlation to a
    # genuinely periodic trace at separation one and period 2^j+1.
    x = multiply(a,v)
    stationary = inner(x,act(P,x)).real
    power = P
    for _ in range(13):
        power = [act(power,row) for row in power]
    partition = sum(sum(x*y for x,y in zip(row,col)) for row,col in zip(P,power))
    periodic = sum(a[i].conjugate()*a[j]*P[i][j]*power[j][i]
                   for i in range(size) for j in range(size))/partition
    assert abs(periodic-stationary) < 1e-9
    print(size, "gauge orbits and", size**2, "projected transfer entries")
    print("ground residual %.3g, relative character residual %.3g" % (err,charerr))
    print("stationary %.12g, trace difference %.3g at period %d" %
          (stationary,abs(periodic-stationary),2**13+1))


if __name__ == "__main__":
    sample_slots()
    exact_momentum()
    fibers()
    derivative_cut()
    heat_losses()
    projected_regression()
