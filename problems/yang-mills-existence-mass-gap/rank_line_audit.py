"""Exact rational calibration and a projected-weight zero test."""
from fractions import Fraction as F
from math import prod

def normal(k):
    return 0 if k%2 else prod(range(1,k,2))

def inner(a,b):
    return sum(x*y*normal(i+j) for i,x in enumerate(a) for j,y in enumerate(b))

def der(a):
    return [x*i for i,x in enumerate(a) if i]

def adjoint(a):
    d=der(a)+[0,0]
    return [x-y for x,y in zip([0]+a,d)]

cases=0
for den in range(3,81):
    for num in range(1,(den+1)//2):
        b=F(num,den)
        if 2*b>=1: continue
        C=b/(1-2*b)
        rho=b/(1-b)
        assert C/(1+C)==rho
        assert (1-2*b)/b==1/C
        cases+=1
print("Gaussian calibrations",cases)

n=0
for j in range(8):
    a=[0]*j+[1]
    for m in (2,4,6,8):
        # b=x^m has a zero and h'=ab. Integrate h' from zero.
        h=[0]*(j+m+1)+[F(1,j+m+1)]
        Ta=adjoint(a)
        assert inner(Ta,h)==inner(a,der(h))==normal(2*j+m)
        assert inner(Ta,Ta)==inner(der(a),der(a))+inner(a,a)
        V=inner(h,h)-inner([1],h)**2
        assert V*inner(Ta,Ta)>=inner(Ta,h)**2
        n+=1
print("weighted adjoint and zero tests",n)
