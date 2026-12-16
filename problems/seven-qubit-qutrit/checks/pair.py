"""Replay the two-site estimate with direct integer Pauli coefficients.

The code below uses tensor amplitudes on two sets of sites. It does not
depend on Schur decomposition, a solver, or a numerical null space.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from math import comb
from pathlib import Path

from three import (amplitudes, check, local_rows, ops, phi, tag, times)


@lru_cache(maxsize=None)
def joint(a,b):
    if (a.count(4)+b.count(4))%2:
        return None
    return (a.count(4),b.count(4),tuple(sorted(
        (a.count(j),b.count(j)) for j in (1,2,3))))


@lru_cache(maxsize=None)
def translate(w):
    p={():1}
    for t in w:
        x,y=((0,0),(1,1),(1,0),(0,1),(1,2))[t]
        g=Counter()
        for u in range(4):
            g[(tag(u,u^x^y),)]+=(-1)**phi(u,x)
        p=times(p,g)
    return p


def equation(s,n):
    w=tuple(map(int,s))
    check(len(w)==7 and all(0<=x<=4 for x in w)
          and sum(x in (1,2,4) for x in w)<=2,'invalid equality')
    a,b=w[:n],w[n:]
    c=Counter()
    c[joint(a,b)]-=128
    for u,x in translate(a).items():
        for v,y in translate(b).items():
            c[joint(u,v)]+=3*x*y
    return c


@lru_cache(maxsize=None)
def pattern(perm,flip,h):
    f={():1}
    for m,R in zip(h,local_rows(perm,flip)):
        for _ in range(m):
            f=times(f,R)
    return f


@lru_cache(maxsize=None)
def group(perm,flip,n,r,k):
    check(0<=2*k<=r<=n,'test vector size')
    h=Counter()
    for a,i,x in amplitudes(r,k):
        for b,j,y in amplitudes(r,k):
            cell=tuple(2*u+v for u,v in zip(a,b))
            counts=tuple(cell.count(c) for c in range(4))+(n-r,)
            h[i,j,counts]+=x*y
    rows=defaultdict(Counter)
    for (i,j,counts),val in h.items():
        if val:
            for w,z in pattern(perm,flip,counts).items():
                rows[i,j][w]+=val*z
    # The two orientations of an alternating pair contribute a factor 2.
    result={}
    for ij,out in rows.items():
        check(all(x%2**k==0 for x in out.values()),'alternating normalization')
        result[ij]={w:x//2**k for w,x in out.items() if x}
    return result


def contribution(lab,z,n):
    if lab[0]=='sq':
        _,i,j=lab
        check(0<=i<=n and 0<=j<=7-n and z==[1],'square index')
        a=(0,)*(n-i)+(1,)*i
        b=(0,)*(7-n-j)+(1,)*j
        return {joint(a,b):1}
    key,r,k,s,l=lab
    check(key in ops and len(z)==(r-2*k+1)*(s-2*l+1)
          and all(type(x) is int for x in z),'invalid test')
    acc=Counter()
    width=s-2*l+1
    for v,perm in ops[key]:
        A=group(perm,key!='a',n,r,k)
        B=group(perm,key!='a',7-n,s,l)
        for (h,t),Bht in B.items():
            small=Counter()
            for (i,j),Aij in A.items():
                a=v*z[i*width+h]*z[j*width+t]
                if a:
                    for p,b in Aij.items():
                        small[p]+=a*b
            for p,b in small.items():
                if b:
                    for q,c in Bht.items():
                        acc[joint(p,q)]+=b*c
    return acc


def upper(n,objective,data,*,pure=False):
    denom=int(data['den'])
    check(denom>0,'nonpositive scale')
    labels=set(joint(a,b) for a,b in product(
        combinations_with_replacement(range(5),n),
        combinations_with_replacement(range(5),7-n)))-{None}
    row=Counter()
    for (i,j),x in objective.items():
        q=contribution(('sq',i,j),[1],n)
        row[next(iter(q))]+=denom*comb(n,i)*comb(7-n,j)*3**(i+j)*x
    for lab,z,value in data['tests']:
        c=int(value)
        check(c>0,'test multiplier')
        for k,x in contribution(lab,z,n).items():
            row[k]+=x*c
    for word,value in data['eq']:
        if word.startswith('Z'):
            w=tuple(map(int,word[1:]))
            check(pure and len(w)==7 and all(0<=x<=4 for x in w)
                  and any(sum(x in factors for x in w) in (1,2)
                          for factors in ((1,2,4),(1,3,4),(2,3,4))),
                  'unexpected zero moment')
            row[joint(w[:n],w[n:])]+=int(value)
        else:
            for k,x in equation(word,n).items():
                row[k]+=x*int(value)
    row.pop(None,None)  # odd total number of type 4 letters
    check(set(row)<=labels,'unexpected moment')
    a=row.pop(joint((0,)*n,(0,)*(7-n)),0)
    b=sum(abs(x) for x in row.values())
    # Each remaining moment has absolute value at most one.
    print(len(labels),'variables,',len(data['tests']),'tests,',len(data['eq']),
          'equations, constant',a,'remainder at most',b,'denominator',denom)
    return a+b,denom


if __name__=='__main__':
    cert=json.loads(Path(__file__).with_name('pair.json').read_text())
    top,den=upper(2,{(1,0):1,(2,0):1},cert)
    check(0<top*10**6<298655*den,'two-site bound missed')
    print('Two-site mass strictly below 0.298655.')
    cert=json.loads(Path(__file__).with_name('triple.json').read_text())
    top,den=upper(3,{(3,0):1},cert,pure=True)
    check(0<top*10**6<221120*den,'pure three-site bound missed')
    print('Pure three-site mass strictly below 0.221120.')
