"""Rational verifier for the restricted four-untouched-bases theorem.

Polynomial equalities necessary for short implication paths are tested
by direct bounds on translated coefficients. Everything here is integral.
The proof producer uses different variables and Bernstein inequalities.
"""
from collections import Counter
from math import comb,gcd
from itertools import product
from functools import lru_cache
if not __debug__:raise SystemExit("Assertions required")

# Let D=1+v+uv. Then 1-2p_i equals uv/D, v/D, 1/D respectively.
# Here 0<=u<=1 and 0<v<=1. The two forms below encode the squared
# heights p_i/(1-p_i). A polynomial is a tuple of (i,j,coefficient).
def terms(c):
    return tuple(sorted((a,b,v) for (a,b),v in c.items() if v))

def subtract(a,b,f=-1):
    c=Counter()
    for i,j,x in a:c[i,j]+=x
    for i,j,x in b:c[i,j]+=f*x
    return terms(c)

@lru_cache(None)
def multiply(a,b):
    c=Counter()
    for i,j,x in a:
        for k,l,y in b:c[i+k,j+l]+=x*y
    return terms(c)

def reduce_poly(p):
    if not p:return ()
    m=min(j for i,j,x in p)
    g=gcd(*(x for i,j,x in p))
    if p[0][2]<0:g=-g
    return tuple((i,j-m,x//g) for i,j,x in p)

def split(p,r):
    # p after substituting X/2 or (1+X)/2. Positive clearing factor 2^degree.
    left=Counter();right=Counter()
    n=max(t[r] for t in p)
    for i,j,c in p:
        d=(i,j)[r]
        x=c<<(n-d)
        left[i,j]+=x
        for k in range(d+1):right[(i,k) if r else (k,j)]+=comb(d,k)*x
    return terms(left),terms(right)

def could_be_zero(p):
    # On the unit square all nonconstant monomials take values in [0,1].
    if not p or p[0][:2]!=(0,0):return True
    c=p[0][2]
    return c+sum(min(x,0) for i,j,x in p[1:])<=0<=c+sum(max(x,0) for i,j,x in p[1:])

weights=(((1,1,1),),((0,1,1),),((0,0,1),))
D=tuple(sorted(sum(weights,())))
Z=[(subtract(D,e),subtract(D,e,1)) for e in weights]
unit=[reduce_poly(subtract(n,d)) for n,d in Z]
def times(frac,x):
    a,b=frac
    c,d=x
    return multiply(a,c),multiply(b,d)
def dot2(i,j,k):
    assert i!=j
    n,d=times(Z[i],Z[j])
    return (subtract(d,n),d) if k==i or k==j else (n,d)
def conditions(k):
    # Node (i,s) is addressed by 2i+s. s=0 stands for z_i, s=1 for 1/z_i.
    for i in range(3):
        for a in (0,1):
            yield 2*i+a,2*i+1-a,unit[i],(),()
    i,j=[i for i in range(3) if i!=k]
    for a,b in ((2*i,2*j+1),(2*j,2*i+1)):
        yield a,b,(),(),()
        yield b,a,(),(),()
    for length in range(1,5):
        for walk in product(range(3),repeat=length+1):
            if any(i==j for i,j in zip(walk,walk[1:])):continue
            i,j=walk[0],walk[-1]
            for s,t in ((0,0),(1,1),(0,1)):
                if i==j and s==t:continue
                # v_end^2 times the product of squared dots equals v_start^2.
                n,d=times(Z[j][::1-2*t],Z[i][::2*s-1])
                for a,b in zip(walk,walk[1:]):
                    n,d=times((n,d),dot2(a,b,k))
                q=reduce_poly(subtract(n,d))
                extra=(i,)*s+(j,)*(1-t)
                yield 2*i+s,2*j+t,q,walk[1:-1],extra

MOVES=[list(conditions(k)) for k in range(3)]
def graph(k,maybe):
    A=[[] for _ in range(6)]
    for a,b,q,inner,extra in MOVES[k]:
        if not q or q in maybe:
            v=[0]*3
            for i in inner:v[i]+=2
            for i in extra:
                if unit[i] not in maybe:v[i]+=1
            A[a].append((b,tuple(v)))
    return A

def costs(k,A,cap):
    # All simple paths in the six-node graph, permitting every overestimated arc.
    finish=2*k+1
    def visit(a,seen,c):
        if a==finish:
            yield c
            return
        for b,d in A[a]:
            if b in seen:continue
            new=tuple(x+y for x,y in zip(c,d))
            if sum(new)<=cap:yield from visit(b,seen|{b},new)
    return set(visit(2*k,{2*k},(0,0,0)))

def reject(maybe):
    low=[0,0,0]
    for k in range(3):
        A=graph(k,maybe)
        options=costs(k,A,5)
        if not options:return 'one side needs six'
        bound=min(map(sum,options))
        if bound>=4:
            # A path with <=7 extra rays has at most three internal
            # nonanchor pairs between consecutive anchor visits.
            allpaths=costs(k,A,11-bound)
            assert options<=allpaths
            for i in range(3):low[i]=max(low[i],min(q[i] for q in allpaths))
    if 2*sum(low)>11:return 'per-plane sum'
    return None

def check():
    raw={q for A in MOVES for a,b,q,inner,extra in A if q}
    raw|=set(unit)
    active={q:q for q in raw if could_be_zero(q)}
    count=Counter()
    def visit(t,depth,code):
        reason=reject(t)
        if reason:
            count[reason]+=1
            count['max depth']=max(count['max depth'],depth)
            return
        assert depth<38,code
        kids=({}, {})
        for q,p in t.items():
            for d,x in zip(kids,split(p,depth%2)):
                if could_be_zero(x):d[q]=x
        count['cuts']+=1
        for i,u in enumerate(kids):visit(u,depth+1,code+str(i))
    visit(active,0,'')
    assert count['cuts']+1==count['one side needs six']+count['per-plane sum']
    print('Candidate equations',len(raw),'initially active',len(active))
    print('Verified all parameter boxes',dict(count))

if __name__=='__main__':check()
