#!/usr/bin/env python3
"""Exact geometric and algebraic controls for perimeter-tails.tex.
These tests do not evaluate a Wilson integral or a physical mass.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations
from math import prod


def dyadic(k):
    return [1<<i for i in range(k.bit_length())]


def triangular():
    vectors={}
    for s in dyadic(128):
        d=[F(min(j+1,s,2*s-1-j),2*s) for j in range(2*s-1)]
        assert sum(d)==F(s,2) and max(d)==F(1,2)
        coeff=[d[0]]+[y-x for x,y in zip(d,d[1:])]+[-d[-1]]
        assert coeff == [F(1,2*s)]*s+[-F(1,2*s)]*s
        vectors[s]=d
    for s,t in product(vectors,repeat=2):
        assert sum(x*y for x,y in zip(vectors[s],vectors[t]))<=min(s,t)
    print("dyadic coefficient comparisons",len(vectors)**2)


def shell_edges(q,h,n,c):
    # Each directed sample uses these positive axis edges before any
    # endpoint reflection. Labels are (axis, axial position, transverse).
    def pos(a):
        return [min(a,b)*x//b for b,x in zip(n,h)]
    v=pos(q)
    for i in range(q,c):
        yield (0,i,tuple(v))
    to=pos(2*q)
    for axis,end in enumerate(to):
        assert 0<=end-v[axis]<=q
        while v[axis]<end:
            yield (axis+1,c,tuple(v))
            v[axis]+=1
    for i in range(c,2*q):
        yield (0,i,tuple(v))


def overlap():
    count=0
    for m in (1,2,3):
        for k in dyadic(8):
            for n in product(dyadic(k),repeat=m):
                # A saturated direction can have n=1 only when k=1
                # or on a one-site test geometry. Test both anyway.
                total=F(0)
                previous=set()
                for q in dyadic(k)[:-1]:
                    occ=defaultdict(int)
                    for h in product(*(range(a) for a in n)):
                        for c in range(q,2*q):
                            edges=list(shell_edges(q,h,n,c))
                            assert len(set(edges))==len(edges)
                            assert len(edges)<=(1+m)*q
                            for e in edges:
                                occ[e]+=1
                    assert not previous.intersection(occ)
                    previous.update(occ)
                    scale=q*prod(n)
                    P=prod(min(q,a) for a in n)
                    assert max(occ.values())*P<=2*scale
                    norm=sum(F(v,scale)**2 for v in occ.values())
                    assert norm<=2*(1+m)*F(q,P)
                    total+=norm
                # Check total including the initial step and straight
                # middle. Axial shifts in different layers are distinct.
                length=4*k
                cost=2+2*total+F(length-2*k,prod(n))
                profile=sum(F(q,prod(min(q,a) for a in n)) for q in dyadic(k))
                assert cost<=4*(1+m)*profile+F(length,prod(n))
                count+=1
    # Fixed axial choice on every shell can spoil transverse spreading.
    q=8
    n=(2*q,2*q)
    counts=defaultdict(int)
    for h in product(range(2*q),repeat=2):
        for e in shell_edges(q,h,n,q):
            if e[0]:
                counts[e]+=1
    assert max(counts.values())*q*q>2*prod(n)
    print("fan overlap profiles",count,"deterministic-layer failure observed")


def winding():
    count=0
    for k in (2,4,8):
        for n in ((k,k),(k,k//2),(k//2,2)):
            for length in (4*k,4*k+1):
                for period in (length,length+1):
                    for h in product(*(range(a) for a in n)):
                        left=[(0,0,(0,0))]
                        for q in dyadic(k)[:-1]:
                            left.extend(shell_edges(q,h,n,2*q-1))
                        middle=[(0,x,h) for x in range(k,length-k)]
                        right=[(j,length-x-int(j==0),y) for j,x,y in left]
                        edges=[(j,x%period,y) for j,x,y in left+middle+right]
                        assert len(edges)==len(set(edges))
                        assert len(edges)==length+2*sum(h)
                        count+=1
    print("wrapped and unwrapped path checks",count)


def triangular_gauge():
    G=list(permutations(range(3)))
    one=G[0]
    def mul(x,y):
        return tuple(x[y[i]] for i in range(3))
    inv={g:next(h for h in G if mul(g,h)==one) for g in G}
    X=(1,2,0)
    def path(seq):
        r=one
        for e in seq:
            r=mul(r,e)
        return r
    total=bad=0
    for L in (1,2,3,4):
        images=set()
        for U in product(G,repeat=L):
            prefix=one
            out=[]
            for u in U:
                direction=mul(mul(inv[prefix],X),prefix)
                out.append(mul(direction,u))
                prefix=mul(prefix,u)
            images.add(tuple(out))
            target=mul(path([X]*L),path(U))
            assert path(out)==target
            bad+=int(path([mul(X,u) for u in U])!=target)
            total+=1
        assert len(images)==len(G)**L
    assert bad>0
    print("adaptive translations",total,"unaligned failures",bad)


def radial():
    for R in (2,3,7,16,31,64):
        correction=F()
        shells=[0]*R
        for x,y in product(range(-R,R+1),repeat=2):
            for i,j in ((1,0),(0,1)):
                low,high=sorted((max(abs(x),abs(y)),max(abs(x+i),abs(y+j))))
                if low!=high and low<R:
                    shells[low]+=1
                    correction+=F(1,(low+1)**2)
        # The log difference of consecutive radii is <= 1/(low+1).
        assert shells==[8*k+4 for k in range(R)]
        assert correction<=8*sum(F(1,k+1) for k in range(R))
    print("radial shell bounds passed")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    triangular()
    overlap()
    winding()
    triangular_gauge()
    radial()

