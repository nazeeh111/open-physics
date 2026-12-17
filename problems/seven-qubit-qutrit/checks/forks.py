"""Integer verification for the pure case with two disjoint paths.

Coefficients are pairs of integers representing A+B*c. Only the final
comparison encloses c, using an integer square root. No numerical SDP data
or library is needed.
"""
from collections import Counter
from functools import cache
from itertools import combinations,product
import json
from math import comb,prod,isqrt
from pathlib import Path
from planes import factor
from stars import words,contract,coefficient
from three import I,P,R,check

NS=(1,4,2)
UNIT=((0,),(0,0,0,0),(0,0))
LEAVES=((1,0),)*2+((0,1),)*2
NODES=(((-1,-1),),LEAVES,((-1,0),(0,-1)))
PAIRS={'a':((0,0,2),1,0),'b':((1,1,0),2,2),'c':((1,0,1),1,-2)}


def wt(t,i):
    return sum(p!=0 and p!=3-i for p in t)


@cache
def key(t):
    w=sum(t,())
    if w.count(4)%2 or wt(w,0) in (1,2) or wt(w,1) in (1,2):
        return None
    v=tuple(tuple(sorted(5-a if a in (2,3) else a for a in part))
            for part in t)
    return min(t,v)


def scalar(out,letter,spin,w,scale):
    for v in product(*(range(n+1) for n in NS)):
        p=tuple((0,)*(n-i)+(letter,)*i for n,i in zip(NS,v))
        z=prod(comb(n,j)*3**j*coefficient(n,i,j)
               for n,i,j in zip(NS,w,v))
        out[key(p)]+=3*scale*z*(-1)**(spin*sum(v))


def shadow(rows,code,scale):
    i,j=map(int,code)
    check(len(code)==2 and 0<=i<=j<3 and j>0,'shadow indices')
    w=tuple(int(k==i)+int(k==j) for k in range(3))
    scalar(rows[0],1,1,w,40*scale)
    scalar(rows[1],1,1,w,10*scale)
    edges=combinations(NODES[i],2) if i==j else product(NODES[i],NODES[j])
    for a,b in edges:
        x,y=a[0]+b[0],a[1]+b[1]
        rows[0][UNIT]-=128*6*scale*(x*x+y*y)
        rows[1][UNIT]-=128*6*scale*2*x*y


@cache
def transform(g,t):
    # Expand twice a local swap per site. planes.factor uses four times
    # a local swap and reconstructs the five matrices on three copies.
    f=factor(g,t)
    div=2**len(t)
    check(all(x%div==0 for x in f.values()),'nonintegral transform')
    return tuple((w,x//div) for w,x in f.items())


@cache
def channel(w,v):
    return prod(coefficient(n,t,wt(z,0)) for n,t,z in zip(NS,w,v))


def identity(rows,name,code,scale):
    check(type(scale) is int,'equation multiplier')
    if name=='h':
        shadow(rows,code,scale)
        return
    t=tuple(map(int,code))
    check(len(t)==7 and all(0<=j<5 for j in t),'word')
    x=wt(t,0)
    check(name in ('e','u','s','f','a','b','c') and
          x<=dict(e=2,u=1).get(name,0),'equation type or support')
    z=(t[:1],t[1:5],t[5:])
    check(all(v==tuple(sorted(v)) for v in z),'group ordering')
    a,b=rows
    g=P if name in ('e','s') else R
    if name=='e':
        a[key(z)]-=128*scale
    if name in PAIRS:
        w,L,H=PAIRS[name]
        a[key(z)]-=128*scale*L
        b[key(z)]-=128*scale*H
    for pieces in product(*(transform(g,m) for m in z)):
        v,u=zip(*pieces)
        c=scale*prod(u)
        if name=='s':
            c*=(-1)**wt(sum(v,()),1)
        if name=='f':
            c*=(-1)**wt(sum(v,()),0)
        if name=='e':
            c*=3
        if name in PAIRS:
            c*=3*channel(w,v)
        a[key(v)]+=c


def add_test(rows,lab,z,scale):
    check(type(scale) is int and scale>0,'positive multiplier')
    if lab==['l']:
        check(z==[1],'leaf vector')
        scalar(rows[0],2,0,(0,2,0),scale)
        rows[0][UNIT]-=128*5*scale
        rows[1][UNIT]-=128*scale
        return
    check(len(lab)==9 and lab[0]=='p','probe label')
    t,spin=lab[1:3]
    rk=list(zip(lab[3::2],lab[4::2]))
    check(t in (0,1,2) and spin in (0,1) and
          all(0<=2*k<=r<=n for n,(r,k) in zip(NS,rk)),'probe parameters')
    dims=[r-2*k+1 for r,k in rk]
    check(len(z)==prod(dims) and all(type(v) is int for v in z),'probe size')
    def index(p):
        return (p[0]*dims[1]+p[1])*dims[2]+p[2]
    tensor=[]
    for p in product(*(range(n*n) for n in dims)):
        i,j=zip(*(divmod(a,b) for a,b in zip(p,dims)))
        tensor.append(z[index(i)]*z[index(j)])
    d=Counter()
    for g,m in (((I,1),),((P,1),),((I,3),(P,-1)))[t]:
        contract(NS,rk,g,t!=0,tensor,m*scale,d,key)
    for k,v in d.items():
        if k is not None:
            rows[0][k]+=v*(-1)**(spin*wt(sum(k,()),2))


def verify(data):
    allowed={key(k) for k in product(*map(words,NS))}-{None}
    check(len(allowed)==1165,'number of marker moments')
    rows=Counter(),Counter()
    for x in data['rows']:
        identity(rows,*x)
    for y in data['tests']:
        add_test(rows,*y)
    a,b=rows
    check((set(a)|set(b))-{None}<=allowed,'unknown moment')
    Q=10**24
    r=isqrt(97*Q*Q)
    def upper(k):
        h=16*Q*a[k]+(r-15*Q)*b[k]
        return max(h,h+b[k]) if k==UNIT else max(abs(h),abs(h+b[k]))
    top=upper(UNIT)
    rest=sum(upper(k) for k in allowed-{UNIT})
    check(top+rest<0,'no contradiction on the two paths')
    return top,rest


if __name__=='__main__':
    data=json.loads(Path(__file__).with_suffix('.json').read_bytes())
    top,rest=verify(data)
    print('two paths excluded, tests',len(data['tests']),'identities',len(data['rows']),
          'constant at most',top,'other coefficients at most',rest)
