"""Exact replay of the input families used for the public interval test.

One pass uses the simple four-ray identity and its inverse, as in cosines.cpp.
The other uses a different grid and forward multiplication only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import subprocess

from rings import decode, colour, triples

if not __debug__:
    raise SystemExit("Run without -O.")
folder=Path("scratch/round38")
scale=90_000_000_000
limits=(0,0,scale//9,scale//5,scale*3113//10000,scale*49//100,scale)


def moves(G,T,i,j):
    if i in G[j]:
        return 0
    marked=frozenset((i,j))
    def build(m,blocked,to_beat):
        best=to_beat
        for B in T:
            if not m.isdisjoint(B):
                continue
            available=[v for v in B if v not in blocked]
            if not available:
                return 1
            if len(available)==1 and best>2:
                x=available[0]
                best=min(best,1+build(m|{x},blocked|G[x],best-1))
        return best
    return build(marked,G[i]|G[j],6)


def check_linear():
    obj=json.loads((folder/'linear-solution.json').read_text())
    G=decode(obj['g6'].encode('ascii'))
    n=len(G)
    T=triples(G)
    assert n==27 and len(T)==11 and len(obj['c'])==n*(n-1)//2
    values=[[Q(i==j) for i in range(n)] for j in range(n)]
    zeros=[]
    paths=[]
    for i,j in combinations(range(n),2):
        c=Q(obj['c'][f'{i},{j}'])
        assert 0<=c<=1 and (j not in G[i] or not c)
        # This comparison includes the 1/9 bound at cost two.
        if moves(G,T,i,j)==2:
            assert 9*c<=1
        if not c and i not in G[j]:
            zeros.append((i,j))
            if any(G[v]&G[j] for v in G[i]):
                paths.append((i,j))
        values[i][j]=values[j][i]=c
    assert all(sum(row[x] for x in B)==1 for row in values for B in T)
    assert all(row[i]+row[j]<=1 for row in values for i in range(n) for j in G[i])
    assert len(zeros)==74
    print('Linear example, 74 zero nonedges. Of these',len(paths),'are joined by length-three paths.')


def audit(G):
    """Outward-rounded intervals, unordered pair ids and a forward-only iteration."""
    n=len(G)
    T=triples(G)
    assert all(len(G[i]&G[j])<=1 for i,j in combinations(range(n),2))
    idx=[[min(i,j)*n+max(i,j) for i in range(n)] for j in range(n)]
    costs=[(i,j,moves(G,T,i,j)) for i,j in combinations(range(n),2)]
    W=scale
    hi=[W]*(n*n)
    lo=[0]*(n*n)
    for i in range(n):
        lo[idx[i][i]]=W
    for i,j,k in costs:
        assert k!=1
        hi[idx[i][j]]=limits[k]
    minimum=min(sum(hi[idx[v][u]] for u in t) for v in range(n) for t in T if v not in t)
    edges=[(i,j) for i in range(n) for j in G[i] if i<j]
    chains=[(idx[u][j],idx[i][v],idx[u][v]) for i,j in edges
            for u in G[i]-{j} for v in G[j]-{i,u}]
    sums=[tuple(idx[v][u] for u in t) for v in range(n) for t in T]
    pairs=[(idx[v][i],idx[v][j]) for i,j in edges for v in range(n)]
    stamp=0
    class No(Exception):
        pass
    def narrow(z,l,h):
        nonlocal stamp
        if l>lo[z]:
            lo[z]=l
            stamp+=1
        if h<hi[z]:
            hi[z]=h
            stamp+=1
        if lo[z]>hi[z] or (lo[z]>=W and z%n!=z//n):
            raise No
    try:
        for it in range(100):
            before=stamp
            for x,y,z in sums:
                narrow(x,W-hi[y]-hi[z],W-lo[y]-lo[z])
                narrow(y,W-hi[x]-hi[z],W-lo[x]-lo[z])
                narrow(z,W-hi[x]-hi[y],W-lo[x]-lo[y])
            for x,y in pairs:
                narrow(y,0,W-lo[x])
                narrow(x,0,W-lo[y])
            for x,y,z in chains:
                narrow(z,(W-hi[x])*(W-hi[y])//W,((W-lo[x])*(W-lo[y])+W-1)//W)
                if not hi[z]:
                    raise No
            if stamp==before:
                break
    except No:
        return True,minimum,it+1
    return False,minimum,it+1


def main():
    check_linear()
    seen=set()
    rows=[]
    cuts={(key,j):root for key,j,root in json.loads(Path("cert/round38.json").read_text())}
    leaves=0
    def tree(node):
        nonlocal leaves
        if not node:
            leaves+=1
            return [0]
        i,j,m,left,right=node
        return [1,i,j,m]+tree(left)+tree(right)
    for key,n in [('eleven',232),('built',19),('order28-linear',43),('cap-passes',200),
                  ('one-ray-one-base',1),('real',50)]:
        sample=(folder/(key+'.g6')).read_bytes().splitlines()
        assert len(sample)==n
        stats=Counter()
        for j,row in enumerate(sample,1):
            G=decode(row)
            bad,low,passes=audit(G)
            stats['excluded']+=bad
            stats['one']+=int(low<scale)
            stats['rounds']=max(stats['rounds'],passes)
            if key=='real':
                assert not bad
            else:
                assert len(G)<=30
                assert colour(G,triples(G)) is None
                data=[sum(1<<u for u in v) for v in G]+[0]*(30-len(G))
                if key=='one-ray-one-base':
                    print('One-ray minimum',Q(low,scale),'present in the four collections',row in seen)
                    assert low>=scale
                else:
                    assert bad==((key,j) not in cuts)
                    rows.append(' '.join(map(str,[30,*data,*tree(cuts.pop((key,j),[]))])))
                    seen.add(row)
        print(key,n,dict(stats),flush=True)
    assert len(rows)==494 and not cuts
    r=subprocess.run(['scratch/cosines30'],input='\n'.join(rows)+'\n',text=True,capture_output=True,check=True)
    assert r.stdout.strip()==f'494 cases checked with {leaves} interval leaves'
    print(r.stdout.strip(),'distinct graph6 rows',len(seen))


if __name__=='__main__':
    main()
