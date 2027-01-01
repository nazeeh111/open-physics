"""Colour an internal graph with upper bounds zero, one, or >=2 old contacts."""
from itertools import combinations,product,permutations
from collections import Counter
import sys
def cases(k):
    P=list(permutations(range(k)));V=range(k);E=list(combinations(V,2))
    for mask in range(1<<len(E)):
        if mask.bit_count()<((k+1)//2):continue
        g=[0]*k
        for i,(u,v) in enumerate(E):
            if mask>>i&1:g[u]|=1<<v;g[v]|=1<<u
        d=list(map(int.bit_count,g))
        if not all(d) or d!=sorted(d) or any((a&b).bit_count()>1 for a,b in combinations(g,2)):continue
        def transform(p):
            return [sum((g[p[i]]>>v&1)<<j for j,v in enumerate(p)) for i in V]
        sym=[]
        for p in P:
            if not all(d[p[i]]==d[i] for i in V):continue
            z=transform(p)
            if z<g:break
            if z==g:sym.append(p)
        else:
            tri=[any((g[j]&g[i]) for j in V if g[i]>>j&1) for i in V]
            for c in product(*[range(2 if n==1 else 1 if n==2 or not tri[i] else 0,3) for i,n in enumerate(d)]):
                if min(c)==2:continue
                if any(tuple(c[j] for j in p)<c for p in sym):continue
                valid=True
                for i in V:
                    if c[i]!=1 or tri[i]:continue
                    if not any(c[j] for j in V if g[i]>>j&1):valid=False
                if not valid:continue
                yield g,c
def grow(g,c):
    used=sum(1<<v for v,x in enumerate(c) if x==2)
    while True:
        new=used|sum(1<<i for i,m in enumerate(g) if (m&used).bit_count()+c[i]>=2)
        if new==used:return used
        used=new
if __name__=='__main__':
    counts=Counter()
    for g,c in cases(int(sys.argv[1])):
        W=grow(g,c)
        counts[len(g)-W.bit_count(),c.count(2)]+=1
        if W.bit_count()==len(g):print(*g,*c)
    print(counts,file=sys.stderr)
