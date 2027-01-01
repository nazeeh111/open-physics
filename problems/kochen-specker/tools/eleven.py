"""Enumerate eleven-basis arrangements by growing the graph of shared rays.

Only the ≤7 shared rays are explicit during graph generation. Each vertex
is labelled by its multiplicity. Fill the missing ports with private rays.
"""
from collections import Counter
from itertools import combinations, permutations, product
from functools import lru_cache
from pathlib import Path
import sys,json
from fan import F,slope,rational,as_i,S,ceil
if not __debug__:raise SystemExit("Use assertions.")

def blocks(g):
    ans=[]
    for i,row in enumerate(g):
        for j in row:
            if i>=j:continue
            q=row&g[j]
            if not q:ans.append((i,j))
            elif j<min(q):ans.append((i,j,min(q)))
    return ans

def canonical(g,k):
    keys=sorted(set((x,len(y)) for x,y in zip(k,g)))
    groups=[[i for i,r in enumerate(g) if (k[i],len(r))==a] for a in keys]
    return (tuple((k[i],len(g[i])) for G in groups for i in G),
            min(tuple(int(a in g[b]) for b,a in combinations(sum(P,()),2))
                for P in product(*(permutations(R) for R in groups))))

@lru_cache(None)
def shared(k):
    if not k:return ((),)
    choices={}
    n=len(k)
    for prev in shared(k[:-1]):
        # A vertex in k bases has at most 2k shared neighbours.
        for d in range(min(2*k[-1],n-1)+1):
            for e in combinations(range(n-1),d):
                g=tuple(r|({n-1} if i in e else set()) for i,r in enumerate(prev))+(set(e),)
                if any(len(a&b)>1 for a,b in combinations(g,2)):continue
                b=blocks(g)
                if any(sum(i in B for B in b)>u for i,u in enumerate(k)):continue
                tag=canonical(g,k)
                if tag not in choices:choices[tag]=g
    return tuple(choices.values())
def arrangements(n):
    r=33-n
    for h in range(1+r//2):
        k=(3,)*h+(2,)*(r-2*h)
        for g in shared(k):
            q=blocks(g)
            for i,a in enumerate(k):
                q.extend([(i,)]*(a-sum(i in z for z in q)))
            if len(q)>11:continue
            q.extend([()]*(11-len(q)))
            b=[];at=len(k)
            for z in q:
                b.append(z+tuple(range(at,at+3-len(z))))
                at+=3-len(z)
            assert at==n
            yield b

def profile(b):
    k=Counter(i for w in b for i in w)
    p=[]
    for i in k:
        L=[tuple(v for v in z if v!=i) for z in b if i in z]
        s=sum(k[v]-1 for pair in L for v in pair)
        a=sum(k[v]>1 for pair in L for v in pair)
        p.append((k[i],s,a,int(any(all(k[v]>1 for v in pair) for pair in L) and k[i]>1)))
    return tuple(sorted(p))

@lru_cache(None)
def upper(k,d,a,both):
    # d is the number of extra neighbours; a the number of shared partners.
    u=as_i(1);base=F(u)
    def A(n):return n*F(2*u/n)-2*base
    def price(x):return ceil(x.h*10**6,S)
    if k==1:
        j=1+d//2;l=1+d-d//2
        return price(j*F(u/j)+l*F(u/l)-2*base) if d else 0
    m=d+a
    if m==0:return 0
    limit=price(k*A(2+rational(m,k)))
    if k==3:
        # A partner of one pair can only beat a leader in the other two.
        limit=min(limit,price(a*A(3)+d*(3*A(rational(8,3))/2)))
    if k==2:
        unit=2*F(u/2)-base
        limit=min(limit,price(a*unit+d*A(3)))
        if a==1 and m==3:
            limit=min(limit,max(53904,price(4*F(u/2)+3*F(2*u/3)-4*base)))
        if a==1 and m==2:
            x=rational(58435,100000)
            z=2*F(x)+F(1-x)+2*F(1-x/2)-3*base
            grad=2*slope(x)-slope(1-x)-slope(1-x/2)
            limit=min(limit,max(price(2*unit),*(price(z+(i-x)*grad) for i in (0,1))))
        if m==3:
            limit=min(limit,55552)
            if a==2 and both:limit=min(limit,price(3*unit))
            if a==2 and not both:
                x=rational(55603,100000)
                z=3*F(x)+2*F(1-x)+2*F(1-x/2)-4*base
                grad=3*slope(x)-2*slope(1-x)-slope(1-x/2)
                limit=min(limit,max(price(z+(i-x)*grad) for i in (0,1)))
    return limit

@lru_cache(None)
def options(v):
    k,s,a,both=v
    ans=[]
    for r in product(range(5),range(3),range(2)):
        b=s+r[0]+2*r[1]+3*r[2]
        if b>4 or b+k>6:continue
        if not sum(r) and (k==1 or a<=1):continue
        if k==3 and a+sum(r)<2:continue
        cost=upper(k,sum(r),a,both)
        ans.append((r,b,cost))
    return ans

@lru_cache(None)
def envelope(v,w):
    k=v[0]
    best=-10**14
    for r,b,c in options(v):
        total=c*1000
        for h,x in enumerate(r,1):
            if h!=k:
                j=((1,2),(1,3),(2,3)).index((min(h,k),max(h,k)))
                total+=(1 if k>h else -1)*x*w[j]
            if b==4:total-=w[3*k+h-1]*x
            else:total+=w[3*h+k-1]*x
        best=max(best,total)
    return best

def scores(rows,prices):
    return [min(sum(envelope(v,w) for v in p) for w in prices) for p in rows]
if __name__=='__main__':
    costs=json.loads(Path("cert/prices.json").read_text())
    assert all(len(w)==12 and all(type(v)==int for v in w) and min(w[3:])>=0 for w in costs)
    for n in range(26,31):
        rows=[profile(b) for b in arrangements(n)]
        a=scores(rows,list(map(tuple,costs)))
        survivors=Counter(max(v[0] for v in p)for p,s in zip(rows,a) if s>=10**9)
        print(n,'arrangements',len(a),'excluded',sum(z<10**9 for z in a),'remaining by maximum multiplicity',dict(survivors),flush=True)
        if n<=27:assert survivors[3]==0
    print("All listed exclusions use integer bounds.")
