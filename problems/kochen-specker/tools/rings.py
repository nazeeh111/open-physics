"""Recheck the public five-cycle certificates and the folded 29-vertex example."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import json
import re

from check import decode, inputs

if not __debug__:
    raise SystemExit("Run without -O.")
folder=Path("scratch/round39")


def validate(G,proof):
    """Sum the inequalities in a sparse polynomial in the free cosines."""
    coeff=Counter()
    rhs=0
    rings=0
    for name,idx,w in proof:
        assert type(w)==int and type(idx)==list and all(type(a)==int and 0<=a<len(G) for a in idx)
        assert len(set(idx))==len(idx)
        if name=='P':
            assert len(idx)==5 and w>=0
            assert all(a in G[b] for a,b in zip(idx,idx[1:]+idx[:1]))
            lhs=list(zip(idx,idx[2:]+idx[:2]))
            rhs+=2*w
            rings+=int(w!=0)
        else:
            v,*frame=idx
            assert (name=='E' and w>=0 and len(frame)==2) or (name=='R' and len(frame)==3)
            assert all(u in G[t] for u,t in combinations(frame,2))
            lhs=[(v,t) for t in frame]
            rhs+=w
        for u,t in lhs:
            if t not in G[u]:
                coeff[min(t,u),max(t,u)]+=w
    assert rhs<0 and min(coeff.values(),default=0)>=0
    return rings


def lists():
    corpus=iter(inputs())
    for n,num,plain in [(25,31,12),(26,1067,351),(27,524,111)]:
        stat=Counter()
        with gzip.open(folder/f'order{n}.jsonl.gz','rt') as stream:
            for j,row in enumerate(stream,1):
                s,sums=json.loads(row)
                assert next(corpus)==(n,j,s.encode('ascii'))
                stat[bool(validate(decode(s.encode('ascii')),sums))]+=1
        assert (sum(stat.values()),stat[False])==(num,plain)
        print(n,num,"proofs, without a ring",stat[False],"with rings",stat[True])
    assert next(corpus,None) is None


def triples(G):
    return [(i,j,k) for i in range(len(G)) for j in G[i] if i<j for k in G[i]&G[j] if j<k]


def colour(G,required,chosen=frozenset()):
    if not required:
        return chosen
    small=min(([i for i in t if not G[i]&chosen] for t in required),key=len)
    for x in small:
        a=colour(G,[t for t in required if x not in t],chosen|{x})
        if a is not None:
            return a
    return None


def three(G):
    def visit(partial):
        if len(partial)==len(G):
            return True
        candidates={v:{0,1,2}-{partial[t] for t in G[v] if t in partial}
                    for v in range(len(G)) if v not in partial}
        x=min(candidates,key=lambda y:(len(candidates[y]),-len(G[y])))
        return any(visit({**partial,x:a}) for a in candidates[x])
    return visit(dict(zip(triples(G)[0],range(3))))


def pentagons(G):
    for a in range(len(G)):
        for b,e in combinations(sorted(x for x in G[a] if x>a),2):
            for c in G[b]-{e}:
                if c<=a:
                    continue
                for d in G[e]&G[c]:
                    if d>a and d!=b:
                        yield a,b,c,d,e


def pattern(G):
    T=triples(G)
    assert len(G)==29 and len(T)==11
    assert all(len(G[i]&G[j])<=1 for i,j in combinations(range(29),2))
    mult=Counter(v for t in T for v in t)
    assert Counter(mult.values())=={1:25,2:4}
    assert all(sum(mult[i]==2 for i in t)<=1 for t in T)
    return T


def test29():
    raw=(folder/'counterexample.g6').read_bytes().strip()
    G=decode(raw)
    T=pattern(G)
    assert sum(map(len,G))==2*(30+3*len(T))
    # Exhaust ordinary choices, independently of the angle argument.
    assert colour(G,T) is None
    lines=(folder/'counterexample.txt').read_text().splitlines()
    assert lines[1]=='g6: '+raw.decode('ascii')
    C=[[2 if i==j else 0 if j in G[i] else 1 for i in range(29)] for j in range(29)]
    for line,total,value in ((lines[5],108,0),(lines[6],18,2)):
        entries=re.findall(r'(\d+)-(\d+)',line.split(':')[-1])
        assert len(entries)==total
        for a,b in entries:
            i,j=int(a),int(b)
            assert i<j and C[i][j]==C[j][i]==1
            C[i][j]=C[j][i]=value
    assert all(sum(row[i] for i in t)==2 for row in C for t in T)
    assert all(row[i]+row[j]<=2 for row in C for i in range(29) for j in G[i])
    values=Counter(sum(C[i][j] for i,j in zip(P,P[2:]+P[:2])) for P in pentagons(G))
    assert sum(values.values())==55 and max(values)<=4 and min(values)==2
    failed=[(i,a,b,j) for a in range(29) for b in G[a] if a<b
            for i in G[a]-{b} for j in G[b]-{i,a} if C[i][j]+C[i][b]+C[a][j]<2]
    assert failed
    print('No colouring. Doubled pentagon sums',dict(values),'failed four-ray tests',len(failed),failed[0])
    # A feasible folded solution says nothing about a distinct-ray embedding.
    # Exclude the graph itself by the necessary count in FAN.md.
    assert 53367*len(T)+13316*30<10**6
    G=decode((folder/'no-three-colours.g6').read_bytes().strip())
    T=pattern(G)
    a=colour(G,T)
    assert a and not three(G)
    assert all(len(a.intersection(t))==1 for t in T) and all(not G[i]&a for i in a)
    print("Second graph has no three-colouring but admits marks",sorted(a))


if __name__=='__main__':
    lists()
    test29()
