"""Try the four different cuts when an additional equator pair is occupied."""
from functools import lru_cache
from collections import Counter,defaultdict
from itertools import permutations,product
from math import comb,gcd
import sys,time
def rep(p):
    return tuple((k,w) for k,w in sorted(p.items()) if w)
def mono(*p):
    a=Counter()
    for x,y,z,c in p:a[x,y,z]+=c
    return rep(a)
def diff(a,b):
    d=Counter(dict(a));d.subtract(dict(b));return rep(d)
def add(a,b):
    return rep(dict((k,v) for k,v in (Counter(dict(a))|Counter()).items())) if not b else at(a,b)
def at(a,b):
    c=Counter(dict(a));c.update(dict(b));return rep(c)
@lru_cache(None)
def mul(a,b):
    d=Counter()
    for (x,y,z),p in a:
        for (i,j,k),q in b:d[x+i,y+j,z+k]+=p*q
    return rep(d)
ID=mono((0,0,0,1))
def prod(*terms):
    v=ID
    for q in terms:v=mul(v,q)
    return v
def sq(x):return mul(x,x)
R=mono((0,0,1,1))
RR=sq(R)
T=mono((0,0,0,2),(0,1,0,2),(1,1,0,2))
P=[mono((0,0,0,1),(0,1,0,1)),mono((0,0,0,1),(1,1,0,1)),mono((0,1,0,1),(1,1,0,1))]
Q=[diff(T,p) for p in P]
def normalize(u):
    if not u:return ()
    l=[min(k[i] for k,c in u) for i in range(3)]
    g=gcd(*(c for k,c in u))*(1 if u[-1][-1]>0 else -1)
    v=tuple(((x-l[0],y-l[1],z-l[2]),c//g) for (x,y,z),c in u)
    if l[0]:v=tuple(((x+l[0],y,z),c) for (x,y,z),c in v)
    while v and max(k[2] for k,c in v)>0:
        m=Counter()
        for (x,y,z),c in v:m[x,y]+=c
        if any(m.values()):break
        h=Counter()
        for (x,y,z),c in v:
            for j in range(z):h[x,y,j]+=c
        v=rep(h)
    return v
CUTS=((0,1),(1,0),(2,0),(2,1))
def ratios(order):
    a,b,c=(P[i] for i in order)
    u,v,w=(Q[i] for i in order)
    D=at(mul(c,T),prod(RR,a,b))
    E=[(prod(c,T),prod(RR,a,b),D),
       (prod(sq(diff(ID,R)),a,b,c,T),sq(at(mul(c,T),prod(R,a,b))),prod(u,v,D)),
       (prod(sq(at(c,mul(R,b))),a,T),prod(b,c,sq(diff(T,mul(R,a)))),prod(u,w,D))]
    for x,y,z in E:assert at(x,y)==z
    return E
def transitions(order,k,s):
    P0=[P[i] for i in order];Q0=[Q[i] for i in order]
    E=ratios(order)
    h={}
    for i in range(3):
        h[i,3]=h[3,i]=(E[i][(i==k)^s],E[i][2])
        for j in range(i):
            y=mul(Q0[i],Q0[j]);x=mul(P0[i],P0[j])
            h[i,j]=h[j,i]=(x if k not in (i,j) else diff(y,x),y)
    un=[normalize(diff(a,b)) for a,b in zip(P0,Q0)]
    t=[*zip(P0,Q0),*zip(Q0,P0)]
    arcs=[]
    for i in range(3):
        for j in (i,i+3):arcs.append((j,(j+3)%6,un[i],(),()))
    a,b=[i for i in range(3) if i!=k]
    for i,j in [(a,b+3),(b,a+3)]:
        arcs.extend([(i,j,(),(),()),(j,i,(),(),())])
    for i,j in permutations(range(6),2):
        if i>=3 and j<3:continue
        fee=(i%3,)*(i>=3)+(j,)*(j<3)
        for r in range(3):
            for midst in product(range(4),repeat=r):
                w=(i%3,)+midst+(j%3,)
                if any(a==b for a,b in zip(w,w[1:])):continue
                num=[t[j][0],t[i][1]];den=[t[j][1],t[i][0]]
                for a,b in zip(w,w[1:]):
                    x,y=h[a,b];num.append(x);den.append(y)
                f=normalize(diff(prod(*num),prod(*den)))
                arcs.append((i,j,f,midst,fee))
    return arcs,un

def states(M,st,k):
    edges,un=M
    route=[[] for _ in range(6)]
    for a,b,q,via,pay in edges:
        if not q or q in st:
            fee=[i for i in pay if un[i] not in st]
            cost=tuple(2*via.count(i)+fee.count(i) for i in range(4))
            route[a].append((b,cost))
    end=k+3
    def go(p,used,spent):
        if p==end:
            yield spent[:3]+(max(2,spent[-1]),)
            return
        for b,c in route[p]:
            if (1<<b)&used:continue
            s=tuple(u+v for u,v in zip(spent,c))
            if sum(s[:3])+max(2,s[3])<=5:
                yield from go(b,used|(1<<b),s)
    return set(go(k,1<<k,(0,)*4))
def reject(M,st):
    need=[0]*4
    demands=[]
    for A,(k,s) in zip(M,CUTS):
        S=states(A,st,k)
        if not S or min(map(sum,S))>4:return 'basic'
        pairs=set()
        for a in S:
            if sum(a)<=3:
                pairs.add(a[:3]+(a[-1]+2,))
            if sum(a)<=4:
                for b in S:
                    if sum(a)+sum(b)<=9:
                        pairs.add(tuple(u+v for u,v in zip(a,b)))
        for i in range(4):need[i]=max(need[i],min(h[i] for h in pairs))
        if sum(need)>9:return 'groups'
        demands.append(pairs)
    return None

def uni(B,r,n):
    out=Counter()
    for ijk,z in B:
        j=ijk[r]
        for k in range(j,n+1):out[ijk[:r]+(k,)+ijk[r+1:]]+=z*comb(n-j,k-j)
    return rep(out)
def bern(T):
    d=tuple(max(a[i] for a,c in T) for i in range(3))
    for i,h in enumerate(d):T=uni(T,i,h)
    return d,T
def bad(x):
    d,T=x
    N=(d[0]+1)*(d[1]+1)*(d[2]+1)
    if len(T)<N:return True
    neg=T[0][1]<0
    return any((q<0)!=neg for a,q in T)
def kids(data,r):
    d,T=data;n=d[r]
    if not n:return data,data
    A=Counter();B=Counter()
    for ijk,z in T:
        j=ijk[r]
        for k in range(j,n+1):A[ijk[:r]+(k,)+ijk[r+1:]]+=z*comb(n-j,k-j)<<(n-k)
        for k in range(j+1):B[ijk[:r]+(k,)+ijk[r+1:]]+=z*comb(j,k)<<k
    return ((d,rep(A)),(d,rep(B)))

def solve(order,depth):
    start=time.monotonic()
    M=[transitions(order,k,s) for k,s in CUTS]
    fs=set(q for arcs,U in M for a,b,q,v,f in arcs if q)
    t={f:n for f in fs if bad(n:=bern(f))}
    print('initial',order,len(fs),len(t),round(time.monotonic()-start,2),flush=True)
    counts=Counter()
    def rec(H,r,box):
        tag=reject(M,H)
        if tag:
            counts[tag]+=1
            return
        if r>=depth:
            counts['unresolved']+=1
            if counts['unresolved']<=22:
                print('live',box,len(H),[sorted(states(A,H,k))[:3] for A,(k,s) in zip(M,CUTS)],flush=True)
            return
        counts['split']+=1
        children=({}, {})
        for f,x in H.items():
            for N,b in zip(children,kids(x,r%3)):
                if bad(b):N[f]=b
        for j,N in enumerate(children):
            ijk=tuple(2*i+j if k==r%3 else i for k,i in enumerate(box))
            rec(N,r+1,ijk)
    rec(t,0,(0,0,0))
    print('end',order,counts,round(time.monotonic()-start,2),flush=True)
    mul.cache_clear()
if __name__=='__main__':
    for s in sys.argv[2:]:solve(tuple(map(int,s)),int(sys.argv[1])*3)
