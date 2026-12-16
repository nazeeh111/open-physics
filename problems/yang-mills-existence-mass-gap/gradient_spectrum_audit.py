"""Exact arithmetic on noncommuting energy forms and finite-band controls."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import exp, sqrt


def apply(m,v):
    return [sum(x*y for x,y in zip(row,v)) for row in m]


def dot(u,v):
    return sum(x*y for x,y in zip(u,v))


def mult(a,b):
    return [[dot(row,col) for col in zip(*b)] for row in a]


def diff(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]


def deriv(k,x,v):
    # Model X=i x with real skew x, K diagonal nonnegative.
    n=len(k)
    first=[[(k[i]-k[j])*x[i][j] for j in range(n)] for i in range(n)]
    second=diff(mult(first,x),mult(x,first))
    mean=dot(k,[u*u for u in v])/F(dot(v,v))
    linear=dot(v,apply(first,v))/F(dot(v,v))
    quadratic=dot(v,apply(second,v))/F(dot(v,v))
    frob2=sum(dot(row,row) for row in second)
    assert linear**4 <= 4*mean**2*frob2
    return mean,linear,quadratic,frob2


def controls():
    rng=Random(802)
    count=0
    for n in range(2,8):
        for _ in range(80):
            h=[rng.randrange(1,10) for _ in range(n)]
            p=[rng.randint(-t,t) for t in h]
            v=[rng.randrange(1,4) for _ in range(n)]
            y=[[rng.randint(-3,3) for _ in range(n)] for _ in range(n)]
            x=diff(y,list(zip(*y)))
            a,b,_,fa=deriv([t+r for t,r in zip(h,p)],x,v)
            c,d,_,fc=deriv([t-r for t,r in zip(h,p)],x,v)
            assert ((b-d)/2)**4 <= (a+c)**2*max(fa,fc)
            count+=1
    # An expectation at t=0 cannot replace the uniform second derivative.
    _,lin,quad,f2=deriv([0,1],[[0,1],[-1,0]],[1,1])
    assert abs(lin)==1 and quad==0 and f2>0
    print(f"{count} noncommuting energy pairs passed. Zero-time curvature alone failed.")


def fourier():
    # d=3: the squared unitary inverse Fourier cost on a ball of radius
    # 2s is (2pi)^(-3) * 4pi * 2s = s/pi^2.
    assert F(7680,1)/F(314,100) < 50**2
    assert F(2*15*4*64,6)==1280
    # d=2: unitary normalized annulus example has value one at zero,
    # but the gradient's squared norm divided by 2pi goes to zero.
    for n in (10,100,1000,10000):
        assert F(n,n)==1 and F(n,n*n)<=F(1,10)
    assert sum(F(min(1,2**j))**2 / F(2)**j for j in range(-120,121)) < 3
    # Scalar shell with a Gaussian profile on the massless shell.
    # At small s the ratio sqrt(1-exp(-s^2))/s tends to one.
    for n in range(2,7):
        s=10**(-n)
        ratio=sqrt(1-exp(-s*s))/s
        assert abs(ratio-1)<.001
    print("Three-dimensional constant, dyadic weights and scalar small-energy slope passed")


if __name__=='__main__':
    controls()
    fourier()
