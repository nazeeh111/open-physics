"""Check the local incidence and simplex assumptions on the A15 model.
Run from kelvin with ./run checks/incidence.py.
These are finite checks. They do not establish smooth regularity.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):
    os.environ[key]='1'
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,product
import sys
sys.path[:0]=['checks','src']
from area_independent import add,sub,site,sites,skeleton
from geometry import torus

def rep(T):
    u=min(T)
    base=sub(u,site(u))
    return tuple(sorted(sub(t,base) for t in T))

def labels(T):
    return tuple(sorted(sites.index(site(v)) for v in T))

def exact():
    pairs=defaultdict(set)
    ends=defaultdict(set)
    for x,n,a,b in skeleton():
        f={x,add(x,n)}
        u,v=({add(x,p) for p in K} for K in (a,b))
        e=u&v
        assert f<e<u and f<e<v
        assert [len(f),len(e),len(u),len(v)]==[2,3,4,4]
        for T in (f,e,u,v):
            assert len(set(labels(T)))==len(T)
            pairs[rep(T)].add(labels(f))
        ends[rep(e)].update((rep(u),rep(v)))
    assert len(ends)==92 and all(len(uv)==2 for uv in ends.values())
    for T,J in pairs.items():
        assert set(combinations(labels(T),2))==J
    return {k:Counter(labels(T) for T in pairs if len(T)==k) for k in (2,3,4)}

def numerical():
    vertices,faces=torus()
    edges=defaultdict(list)
    tips=[set() for _ in vertices]
    for i,j,t,f in faces:
        assert i!=j and len({v for v,_ in f})==len(f)
        for (v,d),(w,e) in zip(f,f[1:]+f[:1]):
            assert v!=w
            tips[v].add((i,j))
            k=(v,w,tuple(e-d)) if v<w else (w,v,tuple(d-e))
            edges[k].append((i,j))
    ans={2:Counter((i,j) for i,j,_,_ in faces)}
    for k,lists in [(3,edges.values()),(4,tips)]:
        ans[k]=Counter()
        for pairs in lists:
            idx=tuple(sorted({i for p in pairs for i in p}))
            assert len(idx)==k and sorted(pairs)==list(combinations(idx,2))
            ans[k][idx]+=1
    return ans

D=exact()
assert D==numerical()
for k,wanted in ((2,54),(3,92),(4,46)):
    assert sum(D[k].values())==wanted
    print(k,"labels per incidence",wanted,"pieces",len(D[k]),"tuples",max(D[k].values()),"max multiplicity")
    # Centered simplex vertex Gram matrix. Entry is (delta_ij-1/k)/2.
    G=[[Fraction(k*(i==j)-1,2*k) for j in range(k)] for i in range(k)]
    for i in range(k):
        assert sum(G[i])==0 and G[i][i]<1
        for j in range(k):
            if i==j:
                continue
            assert G[i][i]-2*G[i][j]+G[j][j]==1
            assert [G[j][t]-G[i][t] for t in range(k)]==[Fraction(int(j==t)-int(i==t),2) for t in range(k)]
        for c in product(range(9),repeat=k):
            if sum(c)!=8 or c[i]:
                continue
            vals=[sum(x*y for x,y in zip(c,row)) for row in G]
            assert vals[i]<max(vals)
print('Simplex normals and opposite-facet samples passed.')
