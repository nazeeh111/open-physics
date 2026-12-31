"""Verify upper bounds by rational Bernstein subdivision.

python3 -BSO check_dual.py
"""
from math import comb,lcm
from functools import lru_cache
import json
from pathlib import Path
from verify_lower import rat,check,Q,I,LN2

scale=10**10
tscale=10**6
lengths=(194,95)

@lru_cache(None)
def basis(n):
    # T_j(2u-1) = sum_h (-1)^(j-h) binom(2j,2h) u^h (1-u)^(j-h).
    div=lcm(*(comb(n,k) for k in range(n+1)))
    B=[]
    for k in range(n+1):
        B.append(tuple(div//comb(n,k)*sum((-1)**(j-h)*comb(2*j,2*h)*comb(n-j,k-h)
                                 for h in range(max(0,k-n+j),min(j,k)+1)) for j in range(n+1)))
    return div,B

def split(v):
    # Both children have denominator multiplied by 2^n.
    n=len(v)-1
    l=[];r=[]
    while v:
        l.append(v[0]<<n)
        r.append(v[-1]<<n)
        n-=1
        v=[x+y for x,y in zip(v,v[1:])]
    return l,r[::-1]
def arc_test(t,C,L):
    # Extension to complex points. Inputs t, L are scaled integers.
    T=rat(t,tscale)
    if T.l>=Q:
        return
    s=-1-T.ln()
    if s.l>=0:
        m=rat(L,200)*(1+rat(C[1],2*scale))
        check(m.h < s.l+rat(94,100).l,'left arc mean',t,L)
        return
    check(s.h<0)
    z=1-200*s/L
    r=(z+(z*z-1).sqrt()).inv()
    p=rat(0)
    for v in C[::-1]:
        p=rat(v,scale)-r*p
    gap=-r.ln()-p
    check(gap.l>rat(4 if t<=400000 else 7,100).h,'left arc slack',t,L,gap)

def verify(t,C,L):
    # C is a Chebyshev polynomial with integer coefficients scaled by scale.
    n=len(C)-1
    check(1<=n<=90 and all(type(v) is int for v in C))
    d,B=basis(n)
    D=d*scale
    P=[sum(x*y for x,y in zip(row,C)) for row in B]
    R=[D+sum(j*x*y for j,(x,y) in enumerate(zip(row,C))) for row in B]
    check(P[-1]<=0,'right edge')
    arc_test(t,C,L)
    lt=rat(t,tscale).ln().l
    def valid(i,H,D,P,R):
        if min(R)<0:return False
        if max(P)<=0:return True
        # x = L (i+j/n)/(100 H). Compare the polynomial to each of
        # two affine functions bounding 2g_t from below after min.
        A=100*H*n
        if any(p*Q*A>2*D*((Q+lt)*A+Q*L*(i*n+j)) for j,p in enumerate(P)):return False
        u=rat(200*H*t,L*(2*i+1)*tscale).ln().l
        A=n*(2*i+1)
        if any(p*Q*A>2*D*((Q+u)*A-2*Q*(i*n+j)) for j,p in enumerate(P)):return False
        return True
    count=0
    depth=0
    stack=[(0,1,D,P,R)]
    while stack:
        i,H,D,P,R=stack.pop()
        depth=max(depth,H.bit_length()-1)
        if valid(i,H,D,P,R):
            count+=1
            continue
        check(H<1<<28,'unproved subinterval',t,L,i,H,min(R)/D,max(P)/D)
        left,right=split(P);p,q=split(R)
        stack.extend([(2*i,2*H,D<<n,left,p),(2*i+1,2*H,D<<n,right,q)])
    return count,depth
def objective(u,co):
    upper=[]
    for m in (0,1):
        R=LN2+2*m*rat(u,tscale).ln()
        for i,(L,C) in enumerate(zip(lengths,co)):
            R+=rat(L,100)*(1+rat(C[1],2*scale))-(m+1-i)*(rat(L,400).ln()+rat(C[0],scale))
        upper.append(R)
    return I(max(a.l for a in upper),max(a.h for a in upper))
def verify_cover(file,start):
    rows=json.loads(Path(file).read_text())
    Dtarget=rat(68 if start==278000 else 66).ln()
    total=depth=0
    maximum=-10**100
    for t,u,cs in rows:
        check(type(t) is type(u) is int and 0<t<=start<u<=2*tscale,'gap',start,t,u)
        check(len(cs)==2)
        cost=objective(u,cs)
        check(cost.h<Dtarget.l,'upper objective',t,u,cost,Dtarget)
        stats=[verify(t,c,l) for c,l in zip(cs,lengths)]
        maximum=max(maximum,cost.h)
        total+=sum(x for x,y in stats)
        depth=max(depth,max(y for x,y in stats))
        start=u
        print(t,u,cost,*stats,flush=True)
    check(start==2*tscale,'uncovered',start)
    print(len(rows),'intervals',total,'leaves','depth',depth,'maximum log',I(maximum,maximum),'target',Dtarget)
if __name__=='__main__':
    verify_cover('cover-68.json',278000)
    verify_cover('tail-66.json',450000)
