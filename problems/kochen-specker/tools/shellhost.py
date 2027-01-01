"""Rebuild the universe of pairs of contacts and verify its 30-ray exclusion."""
from pathlib import Path
import math,sys,itertools,lzma
import check_five
if not __debug__:raise SystemExit('Enable assertions')
def normalize(x):
    k=math.gcd(*x)
    assert k
    if next(a for a in x if a)<0:k=-k
    return tuple(v//k for v in x)
def plane(a,b):
    i,j,k=a;u,v,w=b
    return normalize((j*w-k*v,k*u-i*w,i*v-j*u))
def orth(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]==0
def graph(R):
    E=[(u,v) for u,v in itertools.combinations(range(len(R)),2) if orth(R[u],R[v])]
    adj=[set() for _ in R]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    T=[(u,v,w) for u,v in E for w in adj[u]&adj[v] if w>v]
    return E,T
def host():
    R=sorted({normalize(x) for x in itertools.product(range(-2,3),repeat=3) if any(x)})
    assert len(R)==49
    X=sorted(set(R)|{plane(a,b) for a,b in itertools.combinations(R,2)})
    assert len(X)==349
    return R,X
def core(X):
    V=list(X)
    while True:
        E,T=graph(V)
        hit=set(itertools.chain.from_iterable(T))
        d=[0]*len(V)
        for u,v in E:d[u]+=1;d[v]+=1
        bad=next((u for u in range(len(V)) if u not in hit or d[u]<3),None)
        if bad is None:return V,E,T
        V.pop(bad)
def main():
    R,X=host()
    V,E,T=core(X)
    assert (len(V),len(E),len(T))==(121,402,74)
    C=[tuple(i+1 for i in t) for t in sorted(E,key=lambda t:t[::-1])]
    B=[tuple(i+1 for i in t) for t in sorted(T,key=lambda t:t[::-1])]
    base=Path('cert/shell')
    covers=(base/'core.txt').read_text().splitlines()
    k,clauses=check_five.cnf(len(V),C,B,covers)
    assert (k,len(clauses))==(3792,10640)
    if '--compare' in sys.argv:
        data=Path('scratch/cross49.cnf').read_text().splitlines()
        assert data[0]==f'p cnf {k} {len(clauses)}'
        assert [list(map(int,line.split())) for line in data[1:]]==[c+[0] for c in clauses]
    print('Original',len(R),'cross product pool',len(X),'remaining',len(V),'edges',len(E),'bases',len(T),'covers',len(covers),'clauses',len(clauses),flush=True)
    with lzma.open(base/'core.rup.xz','rb') as f:
        steps=check_five.verify(k,clauses,f)
    print('Passed',steps,'reverse unit propagation steps up to 30 rays')
if __name__=='__main__':main()
