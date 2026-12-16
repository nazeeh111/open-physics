"""Exact Meixner recurrence and leading-term checks, spectral factor control."""
from fractions import Fraction as F
from math import factorial,comb,pi
from cmath import exp


def moment(j):
    return 960*4**j*factorial(j+4)*factorial(j+1)


def beta(j):
    return sum((-1)**k*comb(j+1,k)/F(7+2*k,2) for k in range(j+2))


def a(n):
    return F(0) if n%2 else F((-1)**(n//2)*comb(n,n//2),2**n)


def multiply(vals):
    out=[F(0)]*(1+len(vals))
    for n,v in enumerate(vals):
        out[n+1]+=(n+1)*v
        if n:
            out[n-1]+=n*v
    return out


def checks():
    assert moment(0)==23040
    for j in range(50):
        assert moment(j)==factorial(9+2*j)*beta(j)
    for n in range(2,26):
        assert 1-F(moment(2*n-1)**2,moment(2*n-2)*moment(2*n))==\
            1-F((2*n+3)*2*n,(2*n+4)*(2*n+1))
    count=0
    for m in (4,18,44,79):
        def f(i):
            return F(1,i+1) if 0<=i<=m else 0
        v=[a(n)*f(n) for n in range(m+1)]
        for n,x in enumerate(multiply(multiply(v))):
            assert x==a(n)*((n+1)**2*(f(n)-f(n+2))+n*n*(f(n)-f(n-2)))
            count+=1
    for m in range(1,8):
        for t in (-2,-1,-.5,0,.5,1,2):
            z=1
            for j in range(m):
                z*=1-t*exp(-1j*pi*(2*j+1)/(2*m))
            assert abs(abs(z)**2/(1+t**(2*m))-1)<1e-12
    print("50 moments, 24 ratios,",count,"recurrence entries, 49 factors")


if __name__=="__main__":
    checks()
