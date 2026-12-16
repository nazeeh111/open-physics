#!/usr/bin/env python3
"""Exact binomial rank, triangular gauge integration, and short-cycle controls."""
from itertools import product
from math import comb

checks=0
for m in range(3,91):
    for k in range(m//3+1):
        for j in range(k+1):
            D=sum(comb(m-j,h) for h in range(k-j+1))
            lhs=comb(m,j)*D
            rhs=comb(m,k)*comb(k,j)
            assert lhs <= 2*rhs
            checks+=1
assert 6*(1+5) > comb(6,2)*2
print("rank controls",checks)

for N in (4,5,6,7,8):
    def shift(x,i,s=1):
        return tuple((a+s*int(k==i))%N for k,a in enumerate(x))
    def side(x,i,s=1):
        return (x if s==1 else shift(x,i,-1),i)
    def square(x,i,j):
        return {(x,i),(x,j),(shift(x,i),j),(shift(x,j),i)}
    z=(0,0,0)
    V=list(product(range(N),repeat=3))
    E={(v,i) for v in V for i in range(3)}
    found={(v,i) for v,i in E if v[i]!=N-1 and all(c==0 for c in v[:i])}
    assert len(found)==len(V)-1
    for i in range(3):
        found.add(side(z,i,-1))
    chosen=set()
    def add(p,e):
        assert p-found=={e}
        found.add(e)
        chosen.add(frozenset(p))
    for j in range(1,N):
        for k in range(N):
            add(square((0,j-1,k),1,2),((0,j,k),2))
    for k in range(1,N):
        add(square((0,N-1,k-1),1,2),((0,N-1,k),1))
    for i in range(1,N):
        for j,k,l in product(range(N),range(N),(1,2)):
            add(square((i-1,j,k),0,l),((i,j,k),l))
    for j,k in product(range(N),repeat=2):
        if j+k==0:
            continue
        l=2 if k else 1
        v=(N-1,j,k)
        add(square(shift(v,l,-1),0,l),(v,0))
    assert len(chosen)==2*N**3-2 and found==E

    dirs=list(product(range(3),(-1,1)))
    totals=[]
    for length in (4,5):
        root_cycles=set()
        for steps in product(dirs,repeat=length):
            x=z
            cycle=[]
            for i,s in steps:
                cycle.append(side(x,i,s))
                x=shift(x,i,s)
            if x==z and len(set(cycle))==length:
                root_cycles.add(frozenset(cycle))
        totals.append(len(root_cycles)*N**3//length)
    assert totals==[3*N**3+3*N**2*int(N==4),3*N**2*int(N==5)]
    print("side",N,"faces",len(chosen),"four and five cycles",totals)

