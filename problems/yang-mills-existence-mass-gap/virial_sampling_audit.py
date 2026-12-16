#!/usr/bin/env python3
"""Exact sampling checks with nonzero trace polynomials and nonsymmetric virials."""
from fractions import Fraction as Q
from math import comb
from random import Random
rng=Random(33791)


def integ_tri(i,t,b):
    # Integral of (b-|x|)_+*(x+t)^i.
    return sum(comb(i,j)*t**(i-j)*Q(2*b**(j+2),(j+1)*(j+2))
               for j in range(0,i+1,2))


def evaluate(R,b):
    # A discrete even probability to test the exact second-difference identity.
    rho={Q(-1,16):Q(1,4),Q(1,16):Q(1,4),Q(0):Q(1,2)}
    c=[rng.randrange(-10,11) for _ in range(6)]
    p=Q(rng.randrange(1,21),7)
    a,z=rng.randrange(-10,11),rng.randrange(-10,11)
    def J(t):
        return a+z*t+p*t*t-sum(Q(2*v,(i+1)*(i+2))*t**(i+2) for i,v in enumerate(c))
    sample=(b-1)**2*p+sum(w*(J(R*t)-(J(R*(t+b))+J(R*(t-b)))/2)/R**2
                            for t,w in rho.items())
    signed=sum(w*v*R**i*integ_tri(i,t,b) for i,v in enumerate(c) for t,w in rho.items())
    assert sample-signed==(1-2*b)*p
    if signed:
        assert sample+signed!=(1-2*b)*p
    return int(signed!=0)


if __name__=='__main__':
    bad=sum(evaluate(R,b) for R in [2,3,7,19,49] for b in range(8,29))
    assert bad>=100
    print("105 exact virial identity cases,",bad,"wrong-sign rejections")
