"""Rational boost and Mellin normalization controls for curl-weight.tex."""
from fractions import Fraction as F
from itertools import product
from math import comb,cos,exp,factorial


def projector(a):
    return sum(((a[i][j]+a[j][i])/2)**2 for i,j in product(range(3),repeat=2)) \
            - sum(a[i][i] for i in range(3))**2/3


def tensor(n,m):
    # Rational hyperbolic coordinates p/m = 2 n / (1-|n|²).
    q=sum(x*x for x in n)
    p=[2*m*x/(1-q) for x in n]
    e=m*(1+q)/(1-q)
    k2=sum(x*x for x in p)
    assert k2+m*m==e*e
    a=[[p[i]*p[j]/(m*m) for j in range(3)] for i in range(3)]
    assert projector(a)==F(2,3)*k2*k2/m**4
    D=[[[p[i]/m*((j==l)+p[j]*p[l]/(m*(m+e)))
         for j in range(3)] for i in range(3)] for l in range(3)]
    total=0
    hits=0
    for i in range(3):
        for j in range(i+1,3):
            curl=[[p[i]*D[j][k][l]-p[j]*D[i][k][l]
                   for l in range(3)] for k in range(3)]
            assert sum(curl[k][k] for k in range(3))==0
            weight=projector(curl)
            total+=weight
            if weight:
                hits+=1
    assert total==k2*k2/(m*m) and hits>=2
    # Omitting a spatial curl orientation would lose positive weight.
    return hits


def beta(m,n):
    # Exact integral of x^(m-1)(1-x)^(n-1), positive integer n.
    return sum((-1)**j*comb(n-1,j)/(m+j) for j in range(n))


def checks():
    total=hits=0
    for n in product((F(-1,5),F(0),F(1,4)),repeat=3):
        if any(n):
            for m in (F(1,100),F(1),F(3,2)):
                hits+=tensor(n,m)
                total+=1
    assert beta(F(6),6)==F(1,2772)
    assert beta(F(7,2),3)/2==F(8,693)
    assert beta(F(7,2),2)*beta(F(10),2)==F(2,3465)
    assert factorial(9)*beta(F(7,2),2)/(4*960)==6
    # After factoring out pi^-4, the free scalar gives F(t)=6 t^-10.
    assert exp(-5/4)*cos(1/8)**2>0.1
    assert cos(1)**2>0.25
    improved=exp(-10)*(8**12-6**12)/48
    original=exp(-1)*(1-2**-12)/120
    assert improved/original>10**7
    print(total,hits,"boost/curl contractions")
    print("Mellin mass 2/3465, smooth multiplier refinement",improved/original)


if __name__=="__main__":
    checks()
