"""Independent small tests for the uncovered-bases extension theorem."""
from math import gcd
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import json
if not __debug__:raise SystemExit('Assertions required.')
def binary():
    # Each of six pairs gives at most one contact. The value 4 denotes none.
    pairs=list(combinations(range(4),2))
    possible=[]
    for i,j in pairs:
        choices=[]
        for v in range(4):
            choices.append(sum(1<<m for m in range(16) if v==2*((m>>i)&1)+((m>>j)&1)))
        possible.append(choices+[0])
    counts=Counter()
    for q in product(range(5),repeat=6):
        hit=0
        for t,v in zip(possible,q):hit|=t[v]
        if hit!=65535:
            counts['extends']+=1
            continue
        assert 4 not in q
        a=[{i^1} for i in range(8)]
        for (x,y),code in zip(pairs,q):
            i=2*x+code//2;j=2*y+code%2
            a[i].add(j);a[j].add(i)
        assert any(len(x&y)>=2 for x,y in combinations(a,2))
        counts['square']+=1
    assert counts=={'extends':15577,'square':48}
    print("Disjoint binary lists:",dict(counts))

def witness():
    d=json.loads(Path('cert/fiveleft.json').read_text())
    V=d['rays']
    assert len(V)==17 and all(len(v)==3 and all(type(r)==int for r in v) and gcd(*v)==1 for v in V)
    assert len({tuple(sign*a for a in v) for sign in (-1,1) for v in V})==34
    R=range(17)
    E={(i,j) for i,j in combinations(R,2) if sum(x*y for x,y in zip(V[i],V[j]))==0}
    H={v for v in combinations(R,3) if all(p in E for p in combinations(v,2))}
    assert E==set(map(tuple,d['edges'])) and H==set(map(tuple,d['bases']))
    assert H=={(3*j,3*j+1,3*j+2) for j in range(5)}
    assert (15,16) not in E
    forbidden={v for v,w in E if w in (15,16)}
    assert forbidden=={2,5,8,11,14}
    feasible=Counter()
    for choice in product((0,1),repeat=17):
        if any(choice[i] and choice[j] for i,j in E):continue
        if all(sum(choice[v] for v in b)==1 for b in H):feasible[choice[-2:]]+=1
    assert set(feasible)=={(0,0),(1,0),(0,1)}
    print(len(V),'rays,',len(E),'edges,',len(H),'bases, 131072 assignments, valid counts',dict(feasible))
if __name__=='__main__':binary();witness()
