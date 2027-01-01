"""Compute mandatory bases of each excluded pattern and the possible pairings."""
from graphs import *
from collections import Counter
import re,sys,json
def targets():
    order=list(map(int,re.search(r'if \(tuned\) top = \{([^}]+)\}',Path('ref/sources/kbH.cpp').read_text())[1].split(',')))
    data=Path('ref/library/recovered.tsv').read_text().splitlines()
    return [g6(data[i].split('\t')[-1]) for i in order]
def models(g):
    forced=triangles(g)
    H=[{*x} for x in forced]
    l=[t for t in pairs(g) if not any(set(t)<=q for q in H)]
    def fit(i,j):
        if i==j or len(set(l[i]+l[j]))!=3:return False
        a,b=set(l[i])^set(l[j])
        return not any(g[v]&g[b] for v in bits(g[a]))
    # On top of pairwise compatibility, check that none of the added edges
    # creates a four-cycle involving a second added edge.
    choices=[[j for j in range(i+1,len(l)) if fit(i,j)] for i in range(len(l))]
    def visit(left,w):
        if not left:
            yield H+w
            return
        i=min(left)
        yield from visit(left-{i},w+[{*l[i]}])
        for j in choices[i]:
            if j not in left:continue
            a,b=set(l[i])^set(l[j])
            if any(g[v]&g[b] for v in bits(g[a])):continue
            g[a]|=1<<b;g[b]|=1<<a
            yield from visit(left-{i,j},w+[set(l[i]+l[j])])
            g[a]^=1<<b;g[b]^=1<<a
    yield from visit(set(range(len(l))),[])
if __name__=='__main__':
    L=Counter()
    for i,A in enumerate(targets()):
        G=list(models(A))
        mn=min(map(len,G));mx=max(map(len,G))
        print(i,len(A),len(pairs(A)),len(triangles(A)),mn,mx,len(G),flush=True)
        L.update(map(len,G))
    print(sum(L.values()),L)
