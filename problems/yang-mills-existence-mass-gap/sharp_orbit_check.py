"""Exact component and crossing witnesses for a one-dimensional periodic slice."""
from itertools import product
from collections import Counter

def trace(H,K,a):
    def idx(x,j): return (x%H,j)
    def label(p): return a[p[0]+H*p[1]]
    def E(t,x,j):
        return (idx(x,j),idx(x+1-t,j+t))
    def bad(e): return min(label(p) for p in e)<0 or label(e[0])!=label(e[1])
    faces=[[E(0,x,j),E(0,x,j+1),E(1,x,j),E(1,x+1,j)]
           for x in range(H) for j in range(K)]
    edges={e for f in faces for e in f if bad(e)}
    parent={e:e for e in edges}
    def root(e):
        if e!=parent[e]: parent[e]=root(parent[e])
        return parent[e]
    for f in faces:
        shared=[e for e in f if e in edges]
        for e in shared[1:]: parent[root(e)]=root(shared[0])
    cs={}
    for e in edges: cs.setdefault(root(e),set()).add(e)
    def diff(e):
        return int((label(e[0])==0)!=(label(e[1])==0))
    for f in faces:
        for C in cs.values():
            assert sum(diff(e) for e in f if e in C)%2==0
    sides=0
    periods=0
    nontrivial=0
    for C in cs.values():
        if any(p[1]==q[1] and p[1] in (0,K) for p,q in C):
            sides+=len(C)
            continue
        period=[sum(diff(E(1,x,j)) for j in range(K) if E(1,x,j) in C)%2
                for x in range(H)]
        assert len(set(period))==1
        if period[0]==0: continue
        periods+=1
        assert len(C)>=H
        for x in range(H):
            s=[]
            for j in range(K):
                if E(1,x,j) in C:
                    if not s or s[-1][1]!=j: s.append([j,j+1])
                    else: s[-1][1]+=1
            assert all(min(label(idx(x,l)),label(idx(x,r)))>=0 for l,r in s)
            assert any(label(idx(x,l))!=label(idx(x,r)) for l,r in s)
            nontrivial+=any(r-l>1 for l,r in s)
    changing=sum(diff((idx(x,0),idx(x,K))) for x in range(H))
    if changing>sides:
        assert periods%2==1
    return periods,nontrivial

def runs():
    total=walls=extended=0
    for H,K in [(3,3),(4,3),(3,4)]:
        for field in product([-1,0,1],repeat=H*(K-1)):
            p,m=trace(H,K,tuple([0]*H)+field+tuple([1]*H))
            assert p%2==1
            total+=1
            walls+=p
            extended+=m
    print('Exhaustive endpoint changes, odd components, long vertical crossings',total,walls,extended)
    for H in (4,8,16):
        for step in (1,3,9):
            K=H*step+3
            states=tuple(0 if t<1+x*step else (-1 if t==1+x*step else 1)
                         for t in range(K+1) for x in range(H))
            p,m=trace(H,K,states)
            assert p%2==1
            print('Delayed wall',H,step,'component and long strings',p,m)
if __name__=='__main__': runs()
