"""Standalone checker for the local KS-3 exact certificates. Python standard library only."""
import hashlib,json,sys
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path

if not __debug__:raise SystemExit("Please run without -O")
INPUT={
 25:(31,'366601f890255f3b66e5d5077c1ed226332633151e35d2c1a33b96e81b0dd0ad'),
 26:(1067,'927e50ccaa18841a9116912aa4a96cbb1c30fa4740bcbb19ecca2a37a3a1a333'),
 27:(524,'76a391006746eed54815695394c9385474dab0195e7df853e0ebfd1732391c6a')}
def inputs():
    for n,(count,digest) in INPUT.items():
        data=Path(f'ref/sources/data_order{n}_candidates.g6').read_bytes()
        assert hashlib.sha256(data).hexdigest()==digest
        lines=data.splitlines()
        assert len(lines)==count
        for j,g in enumerate(lines,1):
            assert g[0]==n+63
            yield n,j,g
def decode(g):
    n=g[0]-63
    binary=''.join(format(b-63,'06b') for b in g[1:])
    assert 1<=n<=62 and all(63<=b<=126 for b in g[1:]) and len(binary)==6*((n*(n-1)+11)//12)
    assert '1' not in binary[n*(n-1)//2:]
    G=[set() for _ in range(n)]
    for (j,i),b in zip(((u,v) for u in range(n) for v in range(u)),binary):
        if b=='1':G[i].add(j);G[j].add(i)
    return G
def upper(obj,verbose=True):
    V=obj['rays'];n=len(V);vertices=set(range(n))
    assert 0<n<=31
    for p in V:assert len(p)==3 and all(type(x)==int for x in p) and any(p)
    edges=set()
    for i,j in combinations(range(n),2):
        x,y,z=V[i];a,b,c=V[j]
        assert (y*c-b*z,z*a-c*x,x*b-a*y)!=(0,0,0)
        if x*a+y*b+z*c==0:edges.add((i,j))
    triples={t for t in combinations(range(n),3) if set(combinations(t,2))<=edges}
    def unpack(m):
        assert type(m)==int and 0<=m<2**n
        return {i for i in vertices if (m>>i)%2}
    def branch(node,chosen):
        m,*children=node
        missed=unpack(m)
        assert tuple(sorted(missed)) in triples and not chosen&missed
        live=sorted(i for i in missed if all((min(i,j),max(i,j)) not in edges for j in chosen))
        assert len(live)==len(children)
        return sum(branch(c,chosen|{i}) for i,c in zip(live,children)) if live else 1
    leaves=branch(obj['tree'],set())
    assert len(obj['deletions'])==n
    for v,b in enumerate(obj['deletions']):
        s=unpack(b)
        assert v not in s and not set(combinations(sorted(s),2))&edges
        assert all(v in t or len(s.intersection(t))==1 for t in triples)
    if verbose:print('witness verified:',n,'rays,',len(edges),'pairs,',len(triples),'bases,',leaves,'terminal branches,',n,'deletion colourings')
def geometry(G,mode,proof):
    """Check directly that the integer-weighted combination is impossible."""
    assert mode in ('P','A','A+') and isinstance(proof,list) and proof
    def edge(a,b):
        assert 0<=a<len(G) and 0<=b<len(G) and a!=b
        return b in G[a]
    def pair(a,b):return (min(a,b),max(a,b))
    # Nonzero cosine is implied by a simple three-edge path, never by a nonedge alone.
    def pos(a,b):
        return any(u!=b and v!=a and v in G[u] for u in G[a] for v in G[b])
    def path(a,b,c,d):
        assert len({a,b,c,d})==4 and edge(a,b) and edge(b,c) and edge(c,d)
    weight=defaultdict(int)
    if mode=='P':
        for p,q,r,t,m in proof:
            assert all(type(v)==int for v in (p,q,r,t,m)) and m
            path(p,q,r,t)
            weight[('C',pair(p,t))]+=m
            for a,b in ((p,r),(q,t)):
                if not edge(a,b):weight[('S',pair(a,b))]-=m
        assert all(x>=0 for x in weight.values())
        assert any(x>0 and (f=='C' or pos(*ab)) for (f,ab),x in weight.items())
        return
    strictly=False
    # For an inequality f >= 0, the term m*f entering this certificate has m <= 0.
    # U is 1-X, E is 1-X-Y. L and R are products after the path substitution.
    def add(x,y,k):
        if not edge(x,y):weight[pair(x,y)]+=k
    for kind,*v,m in proof:
        assert all(type(x)==int for x in v+[m]) and m
        if kind!='B':assert m<0
        if kind=='B':
            z,a,b,c=v
            assert edge(a,b) and edge(a,c) and edge(b,c)
            for y in (a,b,c):add(z,y,m)
            weight[()]-=m
        elif kind=='U':
            add(*v,-m);weight[()]+=m
            strictly=True
        elif kind=='E':
            z,a,b=v;assert edge(a,b)
            add(z,a,-m);add(z,b,-m);weight[()]+=m
        elif kind=='L':
            p,q,r,t=v;path(*v)
            add(p,t,m);add(p,r,m);add(q,t,m);weight[()]-=m
            strictly |= pos(p,r) and pos(q,t)
        elif kind=='R':
            p,q,r,t,side=v;path(p,q,r,t);assert side in (0,1)
            if side:p,q,r,t=t,r,q,p
            add(p,t,-m);add(p,r,-m);weight[()]+=m
            strictly |= pos(q,t)
        else:raise ValueError(kind)
    assert all(x>=0 for x in weight.values())
    assert strictly or any(x and (not ab or pos(*ab)) for ab,x in weight.items())
def main():
    upper(json.loads(Path('cert/upper.json').read_text()))
    if '--upper' in sys.argv:return
    summary=Counter()
    with open('cert/geometry.jsonl') as stream:
        for n,j,g in inputs():
            line=stream.readline()
            if not line and '--prefix' in sys.argv:print('partial verification only',sum(summary.values()));return
            n1,j1,mode,pf=json.loads(line)
            assert (n1,j1)==(n,j)
            try: geometry(decode(g),mode,pf)
            except Exception:
                print('failure on',n,j);raise
            summary[n,mode]+=1
        assert not stream.read()
    print('geometric certificates verified:',sum(summary.values()),sorted(summary.items()))
if __name__=='__main__':main()
