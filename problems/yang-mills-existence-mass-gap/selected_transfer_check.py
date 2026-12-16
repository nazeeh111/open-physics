#!/usr/bin/env python3
"""Exact finite controls for the selected reflection and weighting arguments.

These finite models test identities and failures if assumptions are dropped.
They do not establish estimates on the full Wilson trajectory.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def geometric_planes():
    tests = 0
    for side, ratio, radius, fine_h in product((52,64),(11,13,11*13),(5,6,7),(9,10,11)):
        fine_period = ratio * side
        buffer = radius+4
        if fine_h>ratio:
            continue
        for t in range(buffer,side//2):
            for dt in (0,1):
                left = ratio*t - ratio*(radius+1)
                right = ratio*(t+dt) + ratio*(radius+1)
                if right >= fine_period//2-ratio:
                    continue
                # Every input of the buffered test lies ahead of the fine buffer.
                assert left >= fine_h
                for shift in (0,-1):
                    doubled_plane = ratio*shift
                    assert (doubled_plane % 2)==(-shift)
                    assert 2*left > doubled_plane
                    assert 2*right < doubled_plane+fine_period
                    # The interval and its reflected interval are disjoint modulo period.
                    assert doubled_plane-left < left
                    assert doubled_plane-right+fine_period > right
                    # Check the reflection of both endpoints before and after refinement.
                    fine = (ratio*t, ratio*(t+dt))
                    mirrored = (ratio*(shift-t-dt),ratio*(shift-t))
                    assert tuple(doubled_plane-x for x in fine[::-1]) == mirrored
                    tests += 1
    assert tests>100
    # Even ratios send the coarse bond reflection to a site reflection.
    assert all((-n)%2==0 for n in (2,4,12))
    return tests


def spin_correlation(lam, times):
    # Two-state stationary symmetric chain with one-step eigenvalue lam.
    times = tuple(sorted(times))
    if len(times)%2:
        return Q(0)
    return lam**sum(b-a for a,b in zip(times[::2],times[1::2]))


def lifted_pair(lam, ratio, shift, t, s):
    # A coarse value is a sign with mean (X_- + 2X_0 + X_+)/6.
    # Distinct outputs use independent randomness given the fine chain.
    profile = ((-1,Q(1,6)),(0,Q(1,3)),(1,Q(1,6)))
    direct = sum(a*b*spin_correlation(lam, (ratio*(shift-t)-i,ratio*s+j))
                 for i,a in profile for j,b in profile)
    amp = sum(a*lam**i for i,a in profile)
    via_transfer = amp**2 * (lam**ratio)**(t+s-shift)
    return direct,via_transfer


def site_and_bond():
    count = negative = 0
    for lam,ratio,shift,t,s in product((Q(1,3),Q(5,8),Q(-1,2)),(3,5,7),(0,-1),(1,2,4),(1,2,4)):
        direct,via = lifted_pair(lam,ratio,shift,t,s)
        assert direct == via
        if t == s:
            if lam>0 or shift==0:
                assert direct>0
            else:
                # A positive transition matrix alone need not have bond positivity.
                assert direct<0
                negative += 1
        base,_ = lifted_pair(lam,ratio,0,t,s)
        assert direct == base*(lam**ratio)**(-shift)
        count+=1
    assert negative==9
    return count,negative


def product_noise():
    # Two-link positive halves on a cyclic group of order two.  The
    # predictions can share hidden variables, but the last draws cannot.
    signs = tuple(product((-1,1),repeat=2))
    modes = (lambda v:1,lambda v:v[0],lambda v:v[1],lambda v:v[0]*v[1])
    degrees = (0,1,1,2)
    count = 0
    for t in (Q(1,3),Q(1,2),Q(5,7)):
        def kernel(v,q):
            return prod((1+t*x*y)/2 for x,y in zip(v,q))
        for i,f in enumerate(modes):
            for q in signs:
                assert sum(kernel(v,q)*f(v) for v in signs) == t**degrees[i]*f(q)
        # A mixture of two independent reflected halves gives a positive Gram matrix.
        laws = ((Q(1,3),Q(1,6),Q(1,6),Q(1,3)),
                (Q(1,2),Q(1,8),Q(1,8),Q(1,4)))
        qgram = [[sum(w[i]*w[j] for w in laws)/2 for j in range(4)] for i in range(4)]
        vgram = [[sum(kernel(v,q)*kernel(u,p)*qgram[i][j]
                      for i,q in enumerate(signs) for j,p in enumerate(signs))
                  for u in signs] for v in signs]
        for i,f in enumerate(modes):
            for j,g in enumerate(modes):
                def pair(gram):
                    return sum(f(v)*g(u)*gram[k][l] for k,v in enumerate(signs)
                               for l,u in enumerate(signs))
                assert pair(vgram) == t**(degrees[i]+degrees[j])*pair(qgram)
                count+=1
        # Shared final signs change the two-link parity multiplier to one.
        assert t**2 != 1
    return count


def weighted_projection():
    # Exterior index j and selected-link index i.  Weights include zeros.
    mean = lambda v: sum(v)/len(v)
    cases = zero_fibres = 0
    for k in (2,8,24,80):
        for raw in ((0,1,0,1),(0,0,0,1),(0,1,1,0),(1,1,1,1)):
            # Normalize amplitudes to make a rare selecting event. The identities
            # must work for every scale and for zero conditional denominators.
            D = tuple(tuple(Q(raw[2*j+i],2**k) for i in range(2)) for j in range(2))
            d = tuple(mean([a*a for a in fibres]) for fibres in D)
            w = mean(d)
            lhs = rhs = Q(0)
            for j in range(2):
                signal = (Q(j+1,3),Q(2-j,5))
                if not d[j]:
                    zero_fibres+=1
                    continue
                num = mean([a*a*z for a,z in zip(D[j],signal)])
                lhs += d[j]/(2*w) * (num/d[j])**2
                rhs += num**2/(2*w*d[j])
                assert num**2 <= d[j]*mean([(a*z)**2 for a,z in zip(D[j],signal)])
            assert lhs == rhs and 0 < lhs <= 1
            cases += 1
    assert zero_fibres>0
    return cases,zero_fibres


def ring(n, polarizers, crossed=False):
    for v in product((-1,1),repeat=n):
        weight = prod(2 if v[i]==v[(i+1)%n] else 1 for i in range(n))
        weight *= prod(3 if v[i]>0 else 1 for i in polarizers)
        if crossed:
            weight *= 3 if v[11]==v[3] else 1
        yield v, weight


def fibre_means(rows,key,f):
    out = {}
    for v,w in rows:
        k = key(v)
        a,b = out.get(k,(0,0))
        out[k] = (a+w*f(v),b+w)
    return {k:Q(a,b) for k,(a,b) in out.items()}


def weighted_walls():
    outer = lambda v:(v[1],v[5])
    inner = lambda v:(v[2],v[4])
    a = lambda v:v[11]
    for crossed in (False,True):
        data = tuple(ring(12,(3,9),crossed))
        b = fibre_means(data,outer,a)
        c = fibre_means(data,inner,a)
        d = fibre_means(data,inner,lambda v:b[outer(v)])
        if crossed:
            # A polarizer connecting both open components invalidates the identity.
            assert c!=d
            continue
        assert c==d
        p = sum(w*b[outer(v)]**2 for v,w in data)
        q = sum(w*c[inner(v)]**2 for v,w in data)
        assert 0 < q < p
        for f in (lambda v:v[2],lambda v:v[4],lambda v:v[2]*v[4]):
            assert sum(w*(a(v)-b[outer(v)])*f(v) for v,w in data)==0
    return len(data), len(c)


def random_independent_sets():
    n = 8
    data = tuple(ring(n,(3,5)))
    a = lambda v:v[1]*v[7]
    b = lambda v:v[2]*v[6]
    true = sum(w*a(v)*b(v) for v,w in data)
    # The unconditional replacement would be wrong.
    assert true*sum(w for v,w in data) != sum(w*a(v) for v,w in data)*sum(w*b(v) for v,w in data)
    marks = tuple(product((0,1),repeat=n))
    selections = []
    for bits in marks:
        s = frozenset(i for i in range(n) if bits[i] and not bits[i-1] and not bits[(i+1)%n])
        selections.append(s)
        assert not any((i+1)%n in s for i in s)
    for s in set(selections):
        key = lambda v:tuple(z for i,z in enumerate(v) if i not in s)
        p,q = fibre_means(data,key,a),fibre_means(data,key,b)
        assert sum(w*p[key(v)]*q[key(v)] for v,w in data)==true
    for bits in marks:
        j = frozenset(i for i in range(n) if bits[i])
        counts = [len(j&s) for s in selections]
        assert sum(counts)==len(j)*len(marks)//8
        # A greedy distance-three packing on a cycle keeps at least ceil(m/5).
        assert Q(counts.count(0),len(marks)) <= Q(7,8)**((len(j)+4)//5)
    return len(marks),len(set(selections))


def optimal_prediction():
    # J contracts the ordinary norm to the reflection norm. The angular
    # compensators below are exact rational substitutes for exp(2|theta|).
    amps = (Q(2,3),Q(1,2),Q(3,4))
    transfer = (Q(1,2),Q(2,3),Q(0))
    u = (Q(3,2),Q(9,4),Q(5,3))
    count = 0
    for n,band,f in product(range(1,13),product((0,1),repeat=3),
                            ((1,1,1),(0,1,-1),(3,0,1),(0,0,1))):
        rates = [(c*t*t)*keep for c,t,keep in zip(u,transfer,band)]
        moment = sum(a*a*z*z*x**n for a,z,x in zip(amps,f,rates))
        moment2 = sum(a*a*z*z*x**(2*n) for a,z,x in zip(amps,f,rates))
        via_adjoint = [a*a*z*x**n for a,z,x in zip(amps,f,rates)]
        optimum = sum(x*x for x in via_adjoint)
        assert moment == sum(v*z for v,z in zip(via_adjoint,f))
        assert moment**2 <= optimum * sum(z*z for z in f)
        assert optimum <= moment2
        # A retained orthogonal component cannot lower the norm in the band.
        norm2=sum(z*z for z in f)
        data=[a*a*z*t**(2*n) for a,z,t in zip(amps,f,transfer)]
        complement2=norm2-sum(y*y for y in data)
        assert complement2 >= 0
        for keep in (Q(0),Q(1,2),Q(1)):
            projected=sum(y*y*b*c**(2*n) for y,b,c in zip(data,band,u))
            retained=projected+complement2*keep**2*band[0]*u[0]**(2*n)
            assert retained >= optimum
            if not keep:
                assert retained==optimum
        if not moment:
            assert optimum==0
        count+=1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    print("Buffered plane cases",geometric_planes())
    print("Exact lifted correlations and negative bond controls",site_and_bond())
    print("Final-noise Gram entries",product_noise())
    print("Change-of-measure cases and zero fibers",weighted_projection())
    print("Polarized ring states and inner wall values",weighted_walls())
    print("Sparse mark patterns and retained subsets",random_independent_sets())
    print("Optimal prediction moment bounds",optimal_prediction())
