#!/usr/bin/env python3
"""Independent rational controls for the layer contraction in perimeter extension."""
from fractions import Fraction as F
from itertools import permutations, product

def transpose(a):
    return tuple(zip(*a))

def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in transpose(b))
                 for row in a)

def combine(a,b,c=1):
    return tuple(tuple(x+c*y for x,y in zip(ax,bx)) for ax,bx in zip(a,b))

def scale(a,c):
    return tuple(tuple(x*c for x in row) for row in a)

def norm2(a):
    return sum(x*x for row in a for x in row)

def tr(a):
    return sum(row[i] for i,row in enumerate(a))

def special_orthogonal():
    X=((0,0,0),(0,0,-1),(0,1,0))
    Y=((0,0,1),(0,0,0),(-1,0,0))
    Z=((0,-1,0),(1,0,0),(0,0,0))
    I=((1,0,0),(0,1,0),(0,0,1))
    casimir=tuple(tuple(sum(mul(transpose(a),a)[i][j] for a in (X,Y,Z))
                        for j in range(3)) for i in range(3))
    assert casimir==scale(I,2)
    # Attach an invariant column, then left translations do not move the
    # rank-one matrix supported on the new trivial factor.
    extended=[tuple(tuple(r)+(0,) for r in a)+((0,0,0,0),) for a in (X,Y,Z)]
    fixed=((0,0,0,0),)*3+((0,0,0,1),)
    assert sum(norm2(mul(a,fixed)) for a in extended)==0
    # Small rationally parametrized tilt of one axis. A fixed orthogonal
    # fourth factor detects the part of the derivative linear in the tilt.
    U=((1,0,0),(0,0,-1),(0,1,0))
    ratios=[]
    for k in range(3,15):
        t=F(1,2**k)
        c=(1-t*t)/(1+t*t)
        s=2*t/(1+t*t)
        R=((1,0,0),(0,c,-s),(0,s,c))
        assert mul(transpose(R),R)==I
        A=Z
        B=mul(mul(R,A),transpose(R))
        diff=combine(A,B,-1)
        comm=combine(mul(A,B),mul(B,A),-1)
        true=combine(combine(mul(A,A),mul(B,B)),mul(B,A),-2)
        assert true==combine(mul(diff,diff),comm)
        assert true!=combine(mul(diff,diff),comm,-1)
        assert abs(tr(mul(comm,U)))==2*s
        ratios.append(abs(tr(mul(true,U)))/norm2(diff))
    assert all(x<y for x,y in zip(ratios,ratios[1:]))
    assert ratios[-1]>4000
    return len(ratios), ratios[-1]

def transfer():
    G=tuple(permutations(range(3)))
    mats=[tuple(tuple(int(p[j]==i) for j in range(3)) for i in range(3)) for p in G]
    def pair(i,j,x):
        return mul(mul(mats[i],x),transpose(mats[j]))
    def contract(layer,x):
        total=scale(x,0)
        for i,j,weight in layer:
            total=combine(total,scale(pair(i,j,x),weight))
        return total
    first=((1,3,3),(2,0,5),(4,1,7))
    second=((3,2,2),(1,4,7),(0,1,2))
    checked=0
    wrong=0
    for start,end in product(mats,repeat=2):
        direct=0
        for (i,j,a),(k,l,b) in product(first,second):
            direct+=a*b*tr(mul(transpose(start),pair(i,j,pair(k,l,end))))
        good=tr(mul(transpose(start),contract(first,contract(second,end))))
        bad=tr(mul(transpose(start),contract(second,contract(first,end))))
        assert direct==good
        wrong+=int(good!=bad)
        checked+=1
    assert wrong>0
    return checked,wrong

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("These tests need assertions.")
    print("SO(3) second derivatives and last ratio",special_orthogonal())
    print("Layer-order comparisons and reversed-order failures",transfer())
