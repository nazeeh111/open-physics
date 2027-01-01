"""Exploration of implication chains when four bases avoid a pole in three bases."""
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from functools import lru_cache
from math import comb,gcd
import sys
if not __debug__:raise SystemExit("Assertions required")

# Let p_i be the fraction of vertical squared norm on the three lines,
# p_0 >= p_1 >= p_2 > 0, sum 1, p_0 <= 1/2.
# variables x in [0,1], y in (0,1]. For delta_i=1-2p_i take
# x=2*delta_0/(delta_0+delta_1) and y=delta_0+2*delta_1.
# monomial entries for numerator p_i, numerator 1-p_i, common denominator.
P=[{(0,0):4,(1,0):-1,(1,1):-1},
   {(0,0):4,(1,0):-1,(0,1):-2,(1,1):1},
   {(0,1):2}]
P.extend([{(0,0):4,(1,0):-1,(1,1):1},
   {(0,0):4,(1,0):-1,(0,1):2,(1,1):-1},
   {(0,0):8,(1,0):-2,(0,1):-2},{(0,0):8,(1,0):-2}])

def vec(*terms):
    c=[0]*7
    for i,m in terms:c[i]+=m
    return tuple(c)
def add(*terms):
    return tuple(map(sum,zip(*terms)))
def minus(x):return tuple(-i for i in x)
def mul(A,B):
    C=Counter()
    for (x,y),m in A.items():
        for (u,v),n in B.items():C[x+u,y+v]+=m*n
    return {k:m for k,m in C.items() if m}

@lru_cache(None)
def poly(m):
    A,B={(0,0):1},{(0,0):1}
    for i,z in enumerate(m):
        for j in range(abs(z)):
            if z>0:A=mul(A,P[i])
            else:B=mul(B,P[i])
    C=Counter(A)
    C.subtract(B)
    C={k:x for k,x in C.items() if x}
    if not C:return ()
    # Cancel powers of y (y>0) and common integer factors.
    g=gcd(*C.values())
    if C[max(C)]<0:g=-g
    low=min(j for i,j in C)
    return tuple(sorted((i,j-low,z//g) for (i,j),z in C.items()))

@lru_cache(None)
def bern(f):
    if not f:return ((0,),)
    a=max(i for i,j,c in f);b=max(j for i,j,c in f)
    return tuple(tuple(sum(c*comb(a-i,u-i)*comb(b-j,v-j) for i,j,c in f if i<=u and j<=v)
        for v in range(b+1)) for u in range(a+1))
def sign(T): # strict even on every closed edge
    return all(x>0 for row in T for x in row) or all(x<0 for row in T for x in row)
def split1(row):
    n=len(row)-1
    return tuple(sum(comb(n-i,j-i)*v for i,v in enumerate(row[:j+1]))<<(n-j) for j in range(n+1))
def halve(T,x):
    if x:T=tuple(zip(*T))
    l=tuple(split1(r) for r in T)
    h=tuple(split1(r[::-1])[::-1] for r in T)
    return (tuple(zip(*l)),tuple(zip(*h))) if x else (l,h)

one=(0,)*7
Z=[vec((i,1),(3+i,-1)) for i in range(3)]
U=[poly(z) for z in Z] # equality z_i=1
def dot(i,j,k):
    if k in (i,j):return vec((3-i-j,1),(6,1),(3+i,-1),(3+j,-1))
    return add(Z[i],Z[j])

# Anchor nodes denote positive t=z_i,1/z_i. The truth variable says
# "positive t marked" for the pair t, -1/t in a surviving plane.
# For incomplete pairs it says to act as if that complementary point existed.
def moves(k,depth=3):
    out=defaultdict(list)
    for a,b in product(range(6),repeat=2):
        if a==b:continue
        i,j=a%3,b%3
        f=Z[i] if a<3 else minus(Z[i])
        h=Z[j] if b<3 else minus(Z[j])
        if i!=k and j!=k and i!=j and (a>=3)!=(b>=3):
            out[a,b].append(((),0,(),()))
        if a>=3 and b<3:continue # no rising walk
        for d in range(depth):
            for through in product(range(3),repeat=d):
                w=(i,)+through+(j,)
                if any(r==s for r,s in zip(w,w[1:])):continue
                m=add(h,minus(f),*(dot(r,s,k) for r,s in zip(w,w[1:])))
                q=poly(m)
                if sign(bern(q)):continue
                pays=tuple([i]*(a>=3)+[j]*(b<3))
                out[a,b].append((q,d*2,pays,w))
    for i in range(3):
        out[i,i+3].append((U[i],0,(),()))
        out[i+3,i].append((U[i],0,(),()))
    i,j=sorted({0,1,2}-{k})
    assert {(a,b) for (a,b),S in out.items() if a%3!=b%3 and ((),0,(),()) in S}=={(i,j+3),(j+3,i),(j,i+3),(i+3,j)}
    return out
MOVES=[moves(k) for k in range(3)]
def enable(st,k):
    L=[]
    for (a,b),opts in MOVES[k].items():
        for q,base,pays,w in opts:
            if not q or q in st:
                yield a,b,base+sum(U[i] not in st for i in pays),w,q
def bound(st,k,witness=False):
    dist=[100]*6;dist[k]=0
    prev={}
    edges=list(enable(st,k))
    for _ in range(5):
        stop=True
        for a,b,c,w,q in edges:
            if dist[a]+c<dist[b]:
                dist[b]=dist[a]+c;prev[b]=(a,c,w,q);stop=False
        if stop:break
    if witness:
        print(k,'need',dist[3+k])
        b=3+k
        while b in prev:
            a,c,w,q=prev[b]
            print(' ',a,'to',b,'cost',c,w,str(q)[:115])
            b=a
    return dist[3+k]
FILT=set(q for M in MOVES for o in M.values() for q,d,pays,w in o if q)
def stats():
    print(len(FILT),'polys',Counter((max(i for i,j,c in q),max(j for i,j,c in q)) for q in FILT))
    for k in range(3):
        print(k,sum(len(v) for v in MOVES[k].values()),bound(FILT,k))
def possible(T):
    return all(bound(T,k)<=5 for k in range(3))
def getroots(depth,level=0):
    start={q:bern(q) for q in FILT if not sign(bern(q))}
    hist=Counter()
    def rec(t,N,r,x,y):
        hist[r]+=1
        if not possible(t):return
        if not r:
            yield x,y,t;return
        left={};right={}
        for q,b in t.items():
            l,h=halve(b,r%2==0)
            if not sign(l):left[q]=l
            if not sign(h):right[q]=h
        for j,d in enumerate((left,right)):
            if r%2==0:yield from rec(d,N*2,r-1,2*x+j,y)
            else:yield from rec(d,N,r-1,x,2*y+j)
    yield from rec(start,1,2*depth,0,0)
    print(sorted(hist.items()))
def point(x,y,eps=1e-7):
    return {q for q in FILT if abs(sum(c*x**i*y**j for i,j,c in q))<eps}
def show(depth):
    stats()
    boxes=list(getroots(depth))
    print('live',len(boxes),'of',4**depth)
    for x,y,L in boxes[:40]:
        print(x,y,len(L),[bound(L,i) for i in range(3)])
    if boxes:
        common=set.intersection(*(set(L) for x,y,L in boxes))
        print('common',len(common),[str(q)[:50] for q in common])
    print('CK')
    for i in range(3):bound(point(0,2/3),i,True)



def vectors(k,T):
    states=[set() for _ in range(6)]
    states[k].add((0,0,0))
    changed=True
    enabled=list(enable(T,k))
    while changed:
        changed=False
        for a,b,c,w,q in enabled:
            if not w:d=(0,0,0)
            else:
                d=tuple(2*w[1:-1].count(i)+(i==a-3 and U[i] not in T)+(i==b and U[i] not in T) for i in range(3))
            assert sum(d)==c
            for v in list(states[a]):
                x=tuple(i+j for i,j in zip(d,v))
                if sum(x)>7 or x in states[b]:continue
                states[b].add(x);changed=True
    return states[3+k]

def classify(T):
    demands=[vectors(k,T) for k in range(3)]
    pairs=[{tuple(r+s for r,s in zip(a,b)) for a in choices for b in choices if sum(a)+sum(b)<=11} for choices in demands]
    if not all(pairs):return 'no pair'
    # A complementary side can spend more than seven on a chain.
    # In that case use only the sum of the charges of the cheaper side.
    for j in range(3):
        for v in demands[j]:
            if sum(v)<4:pairs[j].add(v)
    for a,b,c in product(*pairs):
        if sum(max(x) for x in zip(a,b,c))<=11:return ''
    return 'incompatible'

def verify():
    global MOVES,FILT
    MOVES=[moves(k,4) for k in range(3)]
    FILT=set(q for M in MOVES for o in M.values() for q,d,pays,w in o if q)
    start={q:bern(q) for q in FILT if not sign(bern(q))}
    hist=Counter()
    def rec(t,r,x,y):
        choice=classify(t)
        if choice:
            hist[choice]+=1
            return
        assert r<32,(x,y)
        kids=({}, {})
        for q,b in t.items():
            for d,v in zip(kids,halve(b,r%2==0)):
                if not sign(v):d[q]=v
        for i,d in enumerate(kids):
            rec(d,r+1,2*x+i if r%2==0 else x,2*y+i if r%2 else y)
    rec(start,0,0,0)
    print('Independent angle cover',dict(hist))

if __name__=='__main__':
    if len(sys.argv)>1:show(int(sys.argv[1]))
    else:verify()
