"""Projection experiments for a single basis through the normal and five missed bases."""
from itertools import combinations,product
from collections import Counter
def phase(s):
    return [100*(r%4)+(0 if r<s else r+1-s) for r in range(15)]
def triples(s):
    a=phase(s)
    B=[]
    for u in combinations(range(15),3):
        x,y,z=sorted(a[i] for i in u)
        if all(100<h<200 for h in (y-x,z-y,x+400-z)):B.append(u)
    def rec(used,chosen):
        if len(used)==15:
            yield chosen;return
        i=next(k for k in range(15) if k not in used)
        for t in B:
            if i in t and used.isdisjoint(t):yield from rec(used.union(t),chosen+[t])
    yield from rec(set(),[])
def write(s):
    a=phase(s)
    for Q in triples(s):
        print(s,*a,*(i for t in Q for i in t))
if __name__=='__main__':
    import sys
    for s in range(6):
        if '--cases' in sys.argv:
            write(s)
        else:
            Q=list(triples(s));print(s,phase(s),len(Q),Q[:1])
