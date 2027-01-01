"""A necessary truth-table condition on a component with at most one old contact per vertex."""
from itertools import combinations,permutations
from collections import Counter
from math import isqrt
import sys
def graphs(n):
    R=range(n)
    # Build all square-free adjacency lists in nonincreasing degree order.
    g=[0]*n;seen=set()
    def recur(i,bound):
        if i==n:
            d=[m.bit_count() for m in g]
            key=tuple(d)
            if key not in permcache:
                permcache[key]=[p for p in permutations(R) if all(d[p[j]]==d[j] for j in R)]
            def change(p):
                return tuple(sum(1<<j for j in R if g[k]>>p[j]&1) for k in p)
            h=tuple(g)
            if min(map(change,permcache[key]))==h:yield h
            return
        old=g[i].bit_count()
        if old>bound:return
        for m in range(max(2,old),min(bound,n-1-i+old)+1):
            for z in combinations(range(i+1,n),m-old):
                a=g[i]
                for v in z:g[i]|=1<<v;g[v]|=1<<i
                if all((g[i]&g[j]).bit_count()<=1 for j in range(i)) and all(g[j].bit_count()<=m for j in range(i+1,n)):
                    yield from recur(i+1,m)
                g[i]=a
                for v in z:g[v]^=1<<i
    permcache={}
    yield from recur(0,n-1)
def labels(G):
    n=len(G);R=range(n)
    m=[-1]*n
    def assign(i,h):
        if i==n:
            yield tuple(m)
            return
        for a in range(-int(G[i].bit_count()>2),h+1):
            if a>=0 and any(m[j]==a and G[i]&G[j] for j in range(i)):continue
            m[i]=a
            yield from assign(i+1,max(h,a+1))
    yield from assign(0,0)
def analyze(G,c):
    n=len(G);R=range(n);e=tuple((i,j) for i,j in combinations(R,2) if G[i]>>j&1)
    internal=[(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(R,3) if G[i]>>j&G[i]>>k&G[j]>>k&1]
    mixed=[((1<<i)|(1<<j),1<<c[i]) for i,j in e if c[i]>=0 and c[i]==c[j]]
    if any(not any(t>>i&1 for t in internal) and not any(t>>i&1 for t,_ in mixed) for i in R):return
    P=range(max(c)+1)
    obstacle=(1<<len(P))-1
    models=[]
    for x in range(1<<n):
        if any(x>>i&x>>j&1 for i,j in e):continue
        if any(not x&t for t in internal):continue
        deny=sum(1<<k for k in P if any(x>>i&1 and c[i]==k for i in R))
        need=0
        for t,a in mixed:
            if not x&t:need|=a
        if not (need&deny):models.append((deny,need))
    failures=[y for y in range(1<<len(P)) if all(deny&y or need&~y for deny,need in models)]
    if not failures:return (0,0,0,())
    for f in failures:obstacle&=f
    pairs=[(i,j) for i,j in combinations(P,2) if all(f>>i&1 or f>>j&1 for f in failures)]
    return (len(failures),obstacle.bit_count(),len(pairs),tuple(pairs))
def run(n):
    common=Counter()
    for g in graphs(n):
        stats=Counter();examples={}
        for c in labels(g):
            a=analyze(g,c)
            if a is None:continue
            k=('always' if not a[0] else 'true' if a[1] else 'pair2' if a[2]>=2 else 'pair1' if a[2] else 'other')
            stats[k]+=1;examples.setdefault(k,(c,a))
        print(g,[m.bit_count() for m in g],dict(stats),{k:w for k,w in examples.items() if k in ('other','pair1')},flush=True)
        common.update(stats)
    print(n,dict(common),flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):run(n)
