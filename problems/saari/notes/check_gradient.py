#!/usr/bin/env python3
"""Rational tests of the angular, harmonic and descent estimates.

These are examples and coefficient checks. No numerical approximation to the
minimum normalized Newtonian potential is used.
"""
from fractions import Fraction as Q
from math import comb
from random import Random


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def weighted(m,x):
    return tuple(dot(m,a) for a in zip(*x))


def centered(m,x):
    c = weighted(m,x)
    return [minus(a,c) for a in x]


def gram_test(rng,n):
    masses = [rng.randint(1,13) for _ in range(n)]
    m = [Q(u,sum(masses)) for u in masses]
    def vectors():
        return centered(m,[tuple(Q(rng.randint(-9,9)) for _ in range(3))
                           for _ in range(n)])
    x,v = vectors(),vectors()
    I = sum(w*dot(a,a) for w,a in zip(m,x))
    proj = sum(w*dot(a,b) for w,a,b in zip(m,x,v))/I
    v = [minus(b,tuple(proj*z for z in a)) for a,b in zip(x,v)]
    T = sum(w*dot(b,b) for w,b in zip(m,v))
    assert I > 0 and T > 0
    L = weighted(m,[cross(a,b) for a,b in zip(x,v)])
    l2 = dot(L,L)/(I*T)
    d = 1-l2
    assert 0 <= d <= 1
    C = [[sum(w*(a[i]*a[j]/I+b[i]*b[j]/T) for w,a,b in zip(m,x,v))
          for j in range(3)] for i in range(3)]
    assert sum(C[i][i] for i in range(3)) == 2
    R2 = Q(0)
    max_amp2 = Q(0)
    for i in range(n):
        for j in range(n):
            a = dot(x[i],x[j])/I-dot(v[i],v[j])/T
            b = dot(x[i],v[j])+dot(x[j],v[i])
            R2 += m[i]*m[j]*(a*a+b*b/(I*T))
            X,V = minus(x[i],x[j]),minus(v[i],v[j])
            amp2 = (dot(X,X)/I-dot(V,V)/T)**2/4+dot(X,V)**2/(I*T)
            max_amp2 = max(max_amp2,amp2)
    assert R2 == sum(dot(row,row) for row in C)-2*l2
    assert R2 >= (2*d/3)**2
    axis = L if l2 else (Q(0),Q(0),Q(1))
    a = dot(axis,[dot(row,axis) for row in C])/dot(axis,axis)
    assert R2 >= a*a and R2 >= 2*d-2*a
    assert max_amp2 >= R2
    # The linear term of the squared-distance perturbation, with arbitrary
    # rational positive coefficients in the label quadratic form.
    t = Q(1,19)
    h = t*t*T/I
    lhs,rhs = Q(0),Q(0)
    for i in range(n):
        for j in range(i):
            X,V = minus(x[i],x[j]),minus(v[i],v[j])
            Y = tuple(a+t*b for a,b in zip(X,V))
            w = m[i]*m[j]*rng.randint(1,100)
            lhs += w*(dot(Y,Y)/(1+h)-dot(X,X))
            rhs += w*(2*t*dot(X,V)+t*t*dot(V,V)-h*dot(X,X))
    assert (1+h)*lhs == rhs


def harmonic_test():
    def b(k):
        return Q(comb(2*k,k),4**k)
    # The two binomial factors and the arcsine moments in the integral
    # representation have matching series coefficients.
    moment = Q(1)
    for k in range(1,161):
        moment *= Q(2*k-1,2*k)
        assert moment == b(k) and 4*k*b(k)**2 >= 1
    for K in [2,4,6,16,32,48]:
        weights = [2*Q(K+1-j,K+1) for j in range(1,K+1)]
        assert sum(weights) == K and min(weights[:K//2]) >= 1
        for c in map(Q,[-1,'-3/5','0','5/13','4/5','1']):
            T = [Q(1),c]
            while len(T)<=K:
                T.append(2*c*T[-1]-T[-2])
            assert 1+dot(weights,T[1:]) == sum(
                T[abs(j-l)] for j in range(K+1) for l in range(K+1)
            )/(K+1)
            for r in map(Q,[0,'1/7','4/5',1]):
                assert 1+dot(weights,[r**i*T[i] for i in range(1,K+1)])>=0


def constants():
    assert Q(3,8)*2**5 == 12
    assert Q(3,8)*Q(2,5)**2 >= Q(1,25)
    assert Q(540,5000) <= Q(1,8)
    assert 12*18+Q(1,2) <= 256
    for n in [4,5,9,31,100]:
        for mu in [Q(1,n),Q(1,n**3)]:
            B2,rho = 2/mu,mu**2/n
            # c^2 and eta_0^2 suffice to keep all computations rational.
            c2 = mu**4/(625*B2**5)
            eta2 = c2*rho**10/(5000*B2)**2
            assert eta2 < (mu/20)**2
            assert eta2 <= rho**4/(256*B2**2)
            Khalf = -((-16*B2)//(mu**4*rho**2))
            assert Khalf*mu**4/(4*B2) >= 4/rho**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(902101)
    for n in range(2,15):
        for _ in range(5):
            gram_test(rng,n)
    harmonic_test()
    constants()
    print("PASS 65 rational phase examples, Fejer sums and gap constants")
