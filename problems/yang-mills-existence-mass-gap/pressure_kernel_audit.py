"""Short torus kernel and pressure controls with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import prod


def mul(x,y):
    return tuple(tuple(sum(a*b for a,b in zip(r,c)) for c in zip(*y)) for r in x)


def trace_product(seq):
    x=((1,0),(0,1))
    for y in seq:
        x=mul(x,y)
    return x[0][0]+x[1][1]


def pressure():
    count=0
    p0=((9,4),(5,3))
    for a,b,c in product((1,2,3),repeat=3):
        K=((a,b),(c,1))
        B=mul(K,tuple(zip(*K)))
        B0=mul(p0,tuple(zip(*p0)))
        for v,s,t in ((1,3,9),(2,8,11),(1,3,12),(3,12,20)):
            zv,zs,zt=(trace_product([B]*n) for n in (v,s,t))
            yv,ys,yt=(trace_product([B0]*n) for n in (v,s,t))
            assert zs**(t-v)<=zt**(s-v)*zv**(t-s)
            assert ys**t>=yt**s and yv**s>=ys**v
            assert F(t*(s-v),s*(t-v)) >= F(2,3)
            assert zs**(t*(t-v))*yt**(s*(t-v))<=ys**(t*(t-v))*zt**(t*(s-v))*yv**(t*(t-s))
            count+=1
    return count


def choices():
    # Positive tag probabilities 1/3 and 2/3. An unmarked bond has
    # deterministic likelihood 1/2. Marked bonds see both endpoint tags.
    noisy=((F(1,6),F(1,4)),(F(1,2),F(1,6)))
    regular=((F(1,6),F(1,6)),(F(1,3),F(1,3)))
    def K(x,m):
        return trace_product([noisy if z else regular for z in x]*m)
    good=bad=0
    for n in range(3,10):
        for x in product((0,1),repeat=n):
            for m in (2,3,5):
                eq=K(x,m)==K(x,1)**m
                if min(x)==0:
                    assert eq
                    good+=1
                else:
                    assert not eq
                    bad+=1
    return good,bad


def lifts():
    # A component may straddle the cut of the short period. It still
    # lifts to disjoint isomorphic components when no path winds.
    count=0
    for s in range(10,28):
        x={0,1,s-1,s-2}
        for m in range(2,8):
            allx={i+j*s for i,j in product(x,range(m))}
            seen=set()
            for j in range(m):
                y={(j*s+i)%(m*s) for i in (-2,-1,0,1)}
                assert not y&seen and len(y)==4
                seen|=y
            assert seen==allx
            count+=1
    return count


if __name__=="__main__":
    print("interpolation",pressure(),"lifts",lifts())
    print("local and winding",choices())
