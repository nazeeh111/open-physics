"""Boundary conditions for arbitrary unplaced vertices, five to seven at a time."""
from itertools import combinations,permutations
from collections import Counter
if not __debug__:raise SystemExit("Use assertions.")
def shapes(n):
    V=range(n)
    # Add edges of upper-triangular rows. Degrees may only increase.
    adj=[set() for _ in V]
    seen=set()
    def visit(i,m):
        if i==n:
            rows=tuple(sum(1<<v for v in a) for a in adj)
            if rows in seen:return
            for p in permutations(V):
                if all(len(adj[j])==len(adj[p[j]]) for j in V):
                    seen.add(tuple(sum(1<<p[j] for j in adj[v]) for v in sorted(V,key=p.__getitem__)))
            yield tuple(frozenset(a) for a in adj)
            return
        for q in range(1<<(n-i-1)):
            d=len(adj[i])+q.bit_count()
            if d<m:continue
            add=[j for j in range(i+1,n) if (q>>(j-i-1))&1]
            for j in add:
                adj[i].add(j);adj[j].add(i)
            if all(len(a&b)<=1 for a,b in combinations(adj,2)):
                yield from visit(i+1,d)
            for j in add:
                adj[i].remove(j);adj[j].remove(i)
    yield from visit(0,2)
def names(g):
    V=range(len(g))
    # Build the blocks of equal external contacts as a set partition.
    def put(todo,parts):
        if not todo:
            yield parts;return
        i=min(todo)
        if len(g[i])>=3:yield from put(todo-{i},parts)
        allowed=sorted(j for j in todo-{i} if g[i].isdisjoint(g[j]))
        for t in range(len(allowed)+1):
            for others in combinations(allowed,t):
                if any(g[j]&g[k] for j,k in combinations(others,2)):continue
                block=frozenset((i,)+others)
                yield from put(todo-block,parts+[block])
    yield from put(set(V),[])
def test(g,blocks):
    n=len(g)
    v=range(n);h=range(n,n+len(blocks))
    E=[{i,j} for i,j in combinations(v,2) if i in g[j]]
    for i,b in zip(h,blocks):
        for j in b:E.append({i,j})
    T=[set(t) for t in combinations(range(n+len(blocks)),3) if all(set(p) in E for p in combinations(t,2))]
    if not all(any(j in B for B in T) for j in v):return None
    def can(marked):
        if any(e<=marked for e in E):return False
        for B in T:
            if not B&marked:return any(can(marked|{a}) for a in B if a<n)
        return True
    failed=[]
    for k in range(len(h)+1):
        for a in combinations(h,k):
            if not can(set(a)):failed.append(set(a))
    if not failed:return 'all'
    if set.intersection(*failed):return 'marked'
    assert n>=6
    # If n=6, at most one boundary ray might itself be a new point.
    for skip in h if n==6 else [None]:
        pairs=[q for q in combinations(h,2) if skip not in q and all(b.intersection(q) for b in failed)]
        assert len(pairs)>=2
    return 'pairs'
def run():
    for n in range(5,8):
        graphs=list(shapes(n))
        assert len(graphs)=={5:2,6:4,7:10}[n]
        counts=Counter()
        for g in graphs:
            for p in names(g):
                k=test(g,p)
                if k is not None:counts[k]+=1
        print(n,len(graphs),'graphs, labelled boundary tests',dict(counts),flush=True)
if __name__=='__main__':run()
