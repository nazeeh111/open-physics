#!/usr/bin/env python3
"""Finite exact controls for current-moments.tex (standard Python only)."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, exp, log
from random import Random


def combine(*parts):
    out = {}
    for p in parts:
        for j, v in p.items():
            out[j] = out.get(j, F(0)) + v
    return {j: v for j, v in out.items() if v}


def mul(*parts):
    out = {0: F(1)}
    for p in parts:
        out = combine(*({i+j: x*y} for i,x in out.items()
                        for j,y in p.items()))
    return out


def poly_shift(p, power):
    return {j+power: x for j, x in p.items()}


def scale(p, a):
    return {j: a*x for j,x in p.items()}


def dot(p):
    return {j: j*x for j,x in p.items()}


def integral(p):
    assert all(j>=0 for j in p)
    return sum((F(x,j+1) for j,x in p.items()), F(0))


def A(p):
    return combine(dot(p),scale(p,F(1,2)))


def R(p):
    # R = 1/2 ∂s(s ∂s) plus an arbitrary singular multiplication potential
    return combine(scale(poly_shift(dot(dot(p)),-1),F(1,2)),
                   scale(poly_shift(p,-1),F(-11,3)),
                   scale(poly_shift(p,2),F(4,7)))


def check_identity():
    # Use w=s^(-2q)(1+s)^q. Exact rational curved identity with
    # (log w)··=q s/(1+s)^2. The tested ψ have high-order vanishing
    # at both ends so the boundary terms at fixed q vanish identically.
    tested = 0
    for q in range(2,15):
        den = {0:F(1),1:F(1)}
        w0 = poly_shift(mul(*[den]*(q-2)), -2*q)
        w = mul(w0,den,den)
        v = combine(*({0:F(vv,j+1), j+1:-F(vv,j+1)}
                      for j,vv in w.items()))
        for b in range(4,9):
            psi = poly_shift({i:F((-1)**i*comb(b,i)) for i in range(b+1)},q+3)
            # Clear (1+s) from (A+1/2 dot log w) psi in the square.
            z = combine(mul(den,A(psi)),
                        mul({0:F(-q),1:F(-q,2)},psi))
            source = integral(mul(v,A(psi),R(psi))) - integral(mul(v,R(A(psi)),psi))
            first = integral(mul(w,A(psi),A(psi))) - integral(mul(dot(dot(w)),psi,psi))/4
            square = integral(mul(w0,z,z))
            curve = F(q,4)*integral(mul(poly_shift(w0,1),psi,psi))
            assert source == first == square+curve
            assert source > square > 0
            tested += 1
    print("rational curved-current identities", tested)


def weight_powers():
    for gamma in (F(1,100), F(1,10), F(6,25)):
        for j in range(1,100):
            m = j*(1-gamma)
            q = m+gamma/2
            assert (2-gamma)*q-1 > q/2
            assert 1-gamma/2-q == -(j-1)*(1-gamma)
            assert q-((j-1)*(1-gamma)+gamma/2)==1-gamma
    for n in range(1,14):
        for eps in product([0,1],repeat=n):
            l = sum(eps)
            d = 1
            for j, e in enumerate(eps, start=1):
                d *= j**(1+e)
            assert d>=factorial(n)*factorial(l)
    for p in [1,4,10,100,1000]:
        for k in [10,100,1000]:
            sigma = F(k+1,k)
            b = 9*(sigma+1)+2*p*(sigma-1)-2
            assert b == 16+F(9+2*p,k)
    print("weight shifts, all denominator patterns through n=13, and exponent costs")


def chains():
    rnd=Random(1703)
    for n in range(1,25):
        for run in range(30):
            # The central unscaled block separates two independent jump chains.
            l=rnd.randrange(2*n+1)
            left=rnd.randrange(l+1)
            output=rnd.randrange(2*n+1)
            jumps=[rnd.randrange(-17,18) for _ in range(l)]
            upper=2*n+sum(map(abs,jumps))
            for start,deltas in [(0,jumps[:left]),(output,jumps[left:])]:
                x=start
                for h in deltas:
                    x+=h
                    assert abs(x)<=upper
            # Recursive support list with every new index causally connected.
            times=[0]+[rnd.randrange(-70,71) for _ in range(l)]
            shifts=[0]+[rnd.randrange(-500,501) for _ in range(l)]
            centers=[0]
            for j in range(1,l+1):
                k=rnd.randrange(j)
                intervening=sum(abs(x) for x in shifts[k+1:j+1])
                radius=n*(4+abs(times[k])+abs(times[j]))+2*intervening
                centers.append(centers[k]+rnd.choice([-1,1])*radius)
            assert max(map(abs,centers))<= n*(8*n+2*sum(map(abs,times)))+2*sum(map(abs,shifts))
    print("720 deterministic energy-chain and causal predecessor trials")


if __name__ == "__main__":
    check_identity()
    weight_powers()
    chains()
    print("all checks passed")
