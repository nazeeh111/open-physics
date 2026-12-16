#!/usr/bin/env python3
"""Finite sign and normalization checks for the wedge extension.

Uses exact arithmetic except for the explicitly numerical slit and
longitudinal continuation tests. No integrations of gauge data.
"""
from cmath import cosh, sinh
from fractions import Fraction as Q
from itertools import product
from math import exp, sin, pi, sqrt


def reversals():
    tests = failures = 0
    # Fourier phases of a real symmetric two-particle translate, at
    # multiples of pi/2. Common even test envelopes can be suppressed.
    def f(x,y):
        return 1j**((x+2*y)%4)+1j**((2*x+y)%4)
    for x,y in product(range(-4,5),repeat=2):
        assert f(-x,-y)==f(x,y).conjugate()
        failures+=int(f(-x,y)!=f(x,y).conjugate())
        tests+=1
    assert failures>0
    return tests,failures


def slit():
    # Squared sinc is entire of type tau, real on the line. Its squared
    # magnitude has 4th-order decay. A partial exterior integral already
    # suffices to distinguish the damping sign here.
    trials = 0
    for tau,L in product((.8,1.5,3.),(.5,1.,2.,3.)):
        N=16000
        h=20./(N*tau)
        integral=0.
        for k in range(N):
            y = tau*(L+(k+.5)*h)/2
            integral+=(sin(y)/y)**4
        rhs=4*integral*h/(pi*pi*L)
        assert rhs>exp(-2*L*tau)
        assert rhs<exp(2*L*tau)
        trials+=1
    return trials


def longitudinal():
    n=0
    for t,x,y,lam in product((-.5,.25,1.),(4.5,6.),(-2.,-.5,0.,1.),(sqrt(2),2.5,3.)):
        u = y-1j*pi/2
        z=1j*lam*(t*cosh(u)-x*sinh(u))
        target=-lam*(x*cosh(y)-t*sinh(y))
        assert abs(z-target)<1.e-12 and z.real<0
        n+=1
    return n


def charge():
    n=0
    for p in (Q(-7,3),Q(-1),Q(1),Q(7,3)):
        for energy in (Q(7,3),Q(3),Q(8)):
            # Opposite momenta at the two-creation vertex.
            assert energy*(-p)+energy*p==0
            # Equal momenta at the mixed vertex, including shell measure.
            v=(-energy*p-energy*p)/(2*energy)
            assert v==-p
            for weight in (Q(1,100),Q(2),Q(23,5)):
                assert weight*v!=-p
            n+=1
    return n


def shell():
    trials=0
    # Strip the common pi^{-2}. The angular integral over a unit sphere
    # of n_2^2 n_3^2 is 4 pi / 15. Offdiagonal rest projection is 1/2.
    for m,k,e in ((0,1,1),(3,4,5),(4,3,5),(5,12,13),(7,24,25)):
        assert e*e==m*m+k*k
        s=4*e*e
        angular=Q(4*k**4,15)
        wick=2
        jac=Q(k*k,4*e*e)*Q(e,2*k)
        rest=wick*jac*angular/8
        rho=2*rest
        assert rho==Q(s*s,960)*Q(k,e)**5
        trials+=1
    return trials


def leakage():
    cases=0
    for n in (2,4,8,16):
        # Vectors e_i + 2^{-i}e_0. The leakage is in one common direction.
        x=[Q(1,2**i) for i in range(1,n+1)]
        for u in ([1]*n,[(-1)**i for i in range(n)],list(range(n))):
            gram=lambda i,j: int(i==j)+x[i]*x[j]
            schur=sum(u[i]*u[j]*gram(i,j)**2 for i,j in product(range(n),repeat=2))
            assert schur <= 16*sum(z*z for z in u)
            cases+=1
    # Dropping disjoint mass support would permit a rank-one all-ones Gram.
    n=32
    assert n*n > 16*n
    return cases


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Joint reversal tests and single-slot failures",reversals())
    print("Slit examples and longitudinal shifts",slit(),longitudinal())
    print("Charge, two-body normalization, leakage",charge(),shell(),leakage())
