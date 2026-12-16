#!/usr/bin/env python3
"""Independent checks of the wedge manuscripts' formulas.
Exact arithmetic for Gram interpolation and independent moments.
The support and imaginary-boost controls are numerical.
"""
from cmath import cosh, sinh
from fractions import Fraction as Q
from itertools import product
from math import atan, cos, sin, pi, log, tan, sqrt, prod


def gram():
    trials = 0
    for n in range(1, 12):
        t = [1 + Q(i,n) for i in range(n)]
        for a in (Q(2,5),Q(1),Q(5,4),Q(5),Q(81,25)):
            x = [[1/(u+v) for v in t]+[1/(u+a)] for u in t]
            for i in range(n):
                x[i] = [v/x[i][i] for v in x[i]]
                for j in range(n):
                    if j!=i:
                        x[j] = [b-x[j][i]*c for b,c in zip(x[j],x[i])]
            coeff = [row[-1] for row in x]
            for j,v in enumerate(t):
                assert sum(c/(u+v) for c,u in zip(coeff,t)) == 1/(v+a)
                rhs = prod((a-u)/(v-u) for u in t if u!=v)*prod((u+v)/(u+a) for u in t)
                assert rhs == coeff[j]
            residual = 1/(2*a)-sum(c/(u+a) for c,u in zip(coeff,t))
            assert residual == 1/(2*a)*prod(((a-u)/(a+u))**2 for u in t)
            trials += 1
    return trials


def angular():
    trials = 0
    for alpha in [pi/2,pi/3,pi/4]+[2.**(-i) for i in range(1,19)]:
        for f,j in product((0.,0.1,0.5,0.9,1.),range(32)):
            gamma = 2*atan(f*tan(alpha/2)/4)
            # Velocity sphere, with polar angle gamma about n.
            a = (cos(gamma),sin(gamma)*cos(j*pi/16),sin(gamma)*sin(j*pi/16))
            b = (cos(alpha),sin(alpha),0.)
            v = sqrt(sum((x-y)**2 for x,y in zip(a,b))/sum((x+y)**2 for x,y in zip(a,b)))
            small = min(v,1/v)
            assert abs(log(small/tan(alpha/2))) <= log(4)+1.e-11
            trials+=1
    return trials


def signs():
    trials=0
    for r in (Q(0),Q(1,3),Q(9,10),Q(1)):
        law={(0,0):Q(1)}
        for n in range(1,14):
            nxt = {}
            for (a,b),w in law.items():
                for p,q in product((-1,1),repeat=2):
                    key=(a+p,b+q)
                    nxt[key]=nxt.get(key,Q(0))+w*(1+r*p*q)/4
            law=nxt
            def moment(p,q):
                return sum(w*a**p*b**q for (a,b),w in law.items())/(n**((p+q)//2))
            assert moment(2,0) == 1 and moment(1,1)==r
            assert moment(4,0) == 3-Q(2,n)
            assert moment(3,1) == (3-Q(2,n))*r
            assert moment(2,2) == 1+2*(1-Q(1,n))*r**2
            trials+=1
    return trials


def shift():
    trials=wrong=0
    for u,v,y,d in product((-1.,-.2,.4,1.3),(0.1,pi/3,pi/2),(-1.,0.,1.,2.),(0.3,1.,5.)):
        z = u + 1j*v
        exponent = -1j*d*sinh(y-z)
        # Positive damping for the indicated sign, growth for the opposite.
        assert abs(exponent.real + d*cosh(y-u).real*sin(v)) < 1.e-12
        assert exponent.real < 0
        wrong += int((-1j*d*sinh(y-z.conjugate())).real>0)
        if v==pi/2:
            assert abs(exponent+d*cosh(y-u))<1.e-12
        trials+=1
    assert trials == wrong
    return trials,wrong


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    print("Exact Cauchy projections",gram())
    print("Exact Gaussian moment limits at finite copy count",signs())
    print("Imaginary shifts and wrong-sign failures",shift())
    print("Two-axis containment",angular())
