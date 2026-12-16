#!/usr/bin/env python3
"""Independent exact tests for the theta patch and binary projected distance."""
from fractions import Fraction as Q
from itertools import product

def theta(l,h):
    assert h>=6 and l>=3 and h>=l+2
    pts={(i,j) for i in range(l+1) for j in (0,2,4)}
    pts.update((i,j) for i in (0,l) for j in (1,3))
    assert len(pts)==3*l+7
    edges={(p,((p[0]+dx)%h,(p[1]+dy)%h)) for p in pts for dx,dy in ((1,0),(0,1))}
    induced={e for e in edges if e[-1] in pts}
    assert len(induced)==3*l+8

def binary(t):
    S=(1,-1)
    p={1:t/(2+t),-1:2*t/(1+2*t)}
    def trans(x,y):
        return p[x] if x!=y else 1-p[x]
    kap=2*t/(3*(1+t*t))
    def f(x,y,z):
        return x+2*kap*x*(y/trans(x,y)+z/trans(x,z))
    assert f(1,-1,1)==f(-1,-1,1)
    T=0
    for y,z in product(S,repeat=2):
        a,b=(trans(x,y)*trans(x,z)/2 for x in S)
        T+=a*b/(a+b)*(f(1,y,z)-f(-1,y,z))**2
    rho2=(1-p[1]-p[-1])**2/(1-(p[-1]-p[1])**2)
    assert 0<rho2<1
    assert 1<=T/t**2<=30
    assert 1<=(1-rho2)/t<=5
    return T/t**2

if __name__=='__main__':
    for l in range(4,28):
        for h in range(l+2,l+18):
            theta(l,h)
    for i in range(1,41):
        z=binary(Q(1,2**i))
    assert abs(z-Q(425,18))<Q(1,10**8)
    print("384 induced theta patches, 40 binary bounds, leading T/t² tends to 425/18")
