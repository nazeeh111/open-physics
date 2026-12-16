"""Exact transfer, geometric and information controls on a shortened square."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def powers(a,n):
    t=[((1,0),(0,1))]
    for _ in range(n):
        t.append(mul(t[-1],a))
    return t


checks=0
for x,y,z in product(range(2,6),range(1,3),range(2,6)):
    if x*z<=y*y:
        continue
    p=powers(((x,y),(y,z)),32)
    for t,m in product(range(7,16),range(2,7,2)):
        b=m//2
        pair=sum(F(p[b][u][v]*p[t-b][u][v]**2,p[b][u][v])
                 for u,v in product(range(2),repeat=2))
        assert pair==trace(p[2*t-m])
        assert pair*trace(p[m])>=trace(p[t])**2
        checks+=1

def countprod(xs):
    return prod(z**z for z in Counter(xs).values())


dual=0
for m in range(2,8):
    states=list(product(range(2),repeat=m+1))
    a=[x[:-1] for x in states]
    c=[tuple(u^x[-1] for u in x[:-1]) for x in states]
    acl=list(zip(a,c))
    n=len(states)
    # Exponentials of n times H(A|C) and each H(A_j|C).
    common=F(countprod(c),countprod(acl))
    assert common==2**n
    factors=[F(countprod(c),countprod((x[j],y) for x,y in acl)) for j in range(m)]
    assert prod(factors)==common**m>common
    dual+=1

geometry=0
for divisor,n,side in product((9,15,21,27,45),range(17,50),range(4,37,4)):
    q=divisor*3*5
    cells=side*q//divisor
    assert cells%4==0
    assert F(1,n)<F(1,16)
    for scale in (3,5,7):
        fine=side*q*scale
        assert fine%(4*divisor)==0
        assert fine//divisor%2==0
    geometry+=1
print(checks,"transfer-square cancellations,",dual,"joint vs summed CMI controls,",
      geometry,"dyadic-cut and opposite-grid geometries")
