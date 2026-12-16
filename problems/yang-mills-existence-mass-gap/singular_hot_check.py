#!/usr/bin/env python3
"""Exact checks for the hot trace refinement, with no external packages.

The finite group check tests the positive-definite bump localization.
The root check enumerates abstract roots from Cartan matrices and verifies
the dimensions and powers used in the dyadic Levi decomposition.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def bump():
    group=list(permutations(range(3)))
    one=group[0]
    def mul(x,y):
        return tuple(x[y[i]] for i in range(3))
    inv={x:next(y for y in group if mul(x,y)==one) for x in group}
    def diff(x,y):
        return mul(inv[x],y)
    # In the permutation representation commutators are either identity
    # or 3-cycles, so the defect is 0 or 1. Use beta=log 2.
    count=0
    for hs in product(group,repeat=3):
        v={x:prod(2 if mul(x,h)==mul(h,x) else 1 for h in hs) for x in group}
        for mask in range(1,64):
            B=[g for j,g in enumerate(group) if mask>>j&1]
            lhs=len(group)*sum(v[diff(x,y)] for x,y in product(B,repeat=2))
            assert lhs >= len(B)**2*sum(v.values())
            count+=1
    bad={x:int(x!=one) for x in group}
    assert len(group)*bad[one]<sum(bad.values())
    print("bump controls",count)


def roots(family,r):
    c=[[2*int(i==j) for j in range(r)] for i in range(r)]
    def edge(i,j,m=1):
        c[i][j],c[j][i]=-m,-1
    if family in ("D","E"):
        for i in range(r-2):
            edge(i,i+1)
        edge(1 if family=="D" else 2,r-1)
    else:
        for i in range(r-1):
            edge(i,i+1)
        if family=="B":
            edge(r-2,r-1,2)
        elif family=="C":
            edge(r-1,r-2,2)
        elif family=="F":
            edge(1,2,2)
        elif family=="G":
            edge(0,1,3)
    todo=[tuple(int(i==j) for j in range(r)) for i in range(r)]
    seen=set(todo)
    while todo:
        a=todo.pop()
        for i in range(r):
            b=list(a)
            b[i]-=sum(x*y for x,y in zip(c[i],a))
            v=tuple(b)
            if v not in seen:
                seen.add(v)
                todo.append(v)
            assert len(seen)<=300
    pos=[v for v in seen if min(v)>=0]
    assert 2*len(pos)==len(seen)
    return pos


def dimensions():
    cases=[]
    for r in range(1,9):
        cases.append(("A",r,r*(r+1)//2))
        if r>=2:
            cases.extend((family,r,r*r) for family in ("B","C"))
        if r>=4:
            cases.append(("D",r,r*(r-1)))
    cases += [("G",2,6),("F",4,24),("E",6,36),("E",7,63),("E",8,120)]
    tested=0
    for family,r,n in cases:
        pos=roots(family,r)
        assert len(pos)==n
        for i in range(r):
            q=sum(v[i]>0 for v in pos)
            assert q==1 if r==1 else q>=2
            assert r+2*n==(r-1)+2*(n-q)+1+2*q
            assert 2*q+4-6*q==(0 if r==1 else 4-4*q)
            tested+=1
    print("simple-root deletions",tested,"in",len(cases),"systems")


def cross(x,y):
    a,b,c=x
    u,v,w=y
    return (b*w-c*v,c*u-a*w,a*v-b*u)


def shells():
    for k in range(81):
        t=2**k
        # Rotate so the first vector is axial. Others may vary by order
        # t in its direction and order 1/t in perpendicular directions.
        vectors=[(F(i,t),F(j,t),F(t*l)) for i,j,l in product((-1,0,1),repeat=3)]
        for x,y in product(vectors,repeat=2):
            a,b,c=cross(x,y)
            assert a*a+b*b+c*c<=12
    tail=sum(F(1,8**j) for j in range(81))
    assert 1<tail<F(8,7)
    for D,z,n in product((3,8,14,52,248),(0,1,3),(64,125,512)):
        s=D-z
        assert 3*n*D-D*(n-1)-s==2*n*D+z
        assert -D*(2*n-2)-s==-2*n*D+D+z
    print("dyadic shells",81,"and Haar exponents passed")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    bump()
    dimensions()
    shells()

