"""Compare universal incidence, conditional on numerical tetrahedral incidence extraction."""
import itertools as it, numpy as np
import json,sys
from pathlib import Path
from collections import defaultdict
from stacks import init
def necklace(w):
    a=''.join(str(int(t.isupper()!=w[i-1].isupper()))+str(int(t in "Tt")) for i,t in enumerate(w))
    n=(a+a).index(a,1)
    a=a[:n]
    return min(s[j:]+s[:j] for s in (a,a[::-1]) for j in range(n))
def flagdata(w):
    X,L,V,F,Z=init(w)
    cells=[set() for v in V];sizes={}
    def simplex(s):
        J=sorted(s);t=J[0][1:]
        return tuple((i,x-t[0],y-t[1],z-t[2]) for i,x,y,z in J)
    def cell(i,x):return (i,)+tuple(map(int,x))
    for i,j,t,f in F:
        for k,b in f:
            u,v=cell(i,-b),cell(j,t-b)
            cells[k].update((u,v))
            e=simplex([u,v])
            if e in sizes:assert sizes[e]==len(f)
            sizes[e]=len(f)
    assert all(len(s)==4 for s in cells)
    pairs=defaultdict(list)
    for k,c in enumerate(cells):
        for s in it.combinations(c,3):pairs[simplex(s)].append((k,sorted(s)))
    other={}
    for key,r in pairs.items():
        assert len(r)==2
        for (k,s),(h,t) in [r,r[::-1]]:
            other[k,frozenset(s)]=(h,dict(zip(s,t)),next(iter(cells[h]-set(t))))
    flags=[(i,*v) for i,c in enumerate(cells) for v in it.permutations(sorted(c))]
    ids={v:i for i,v in enumerate(flags)}
    A=np.zeros((len(ids),5),dtype=np.int32)
    for j,(i,a,b,c,d) in enumerate(flags):
        h,m,z=other[i,frozenset([a,b,c])]
        A[j]=sizes[simplex([a,b])],ids[i,b,a,c,d],ids[i,a,c,b,d],ids[i,a,b,d,c],ids[h,m[a],m[b],m[c],z]
    # Verify local paths using only incidence.
    I=np.arange(len(A))
    for p in range(1,5):assert (A[A[:,p],p]==I).all()
    for x,y in it.combinations(range(1,5),2):
        M=A[A[:,x],y];U=I.copy()
        n=np.where(y>x+1,2,3 if x<3 else A[:,0])
        for i in range(1,int(n.max())+1):
            U=M[U]
            assert ((U==I)[n>=i]==(n==i)[n>=i]).all()
    return A
def split(a):
    L=a[:,0].copy()
    for n in range(256):
        size=np.unique(L).size
        for k in range(1,5):
            # Sorted pair ids preserve the old partition
            key=(1+int(L.max()))*M.astype(np.int64)+L[a[:,k]] if k>1 else (1+int(L.max()))*L.astype(np.int64)+L[a[:,k]]
            M=np.unique(key,return_inverse=True)[1].astype(np.int32)
        L=M
        if L.max()+1==size:return L,n+1
    raise AssertionError('color propagation depth')
def main(path):
    rows=list(map(json.loads,Path(path).read_text().splitlines()))[1:]
    Q=[];pos=[0]
    for i,r in enumerate(rows):
        a=flagdata(r['word']);a[:,1:]+=pos[-1]
        Q.append(a);pos.append(pos[-1]+len(a))
        if i%20==0:print(i,pos[-1],flush=True)
    L,n=split(np.vstack(Q))
    print('iterations',n,'states',L.max()+1,flush=True)
    table=defaultdict(list)
    unique=defaultdict(set)
    for r,a,b in zip(rows,pos,pos[1:]):
        label=int(L[a:b].min());v=necklace(r['word'])
        table[label].append((v,r['word'],r['p2']['cost'],r['set']))
        unique[v].add(label)
    common=0
    groups=[]
    for i,Z in sorted(table.items()):
        v={t[0] for t in Z}
        if len(v)>1: print('multiple necklaces',Z)
        common+=int({t[3] for t in Z}=={'train','test'})
        groups.append(dict(label=i,code=sorted(v),words=[t[1] for t in Z],span=float(np.ptp([t[2] for t in Z]))))
    print('flag groups',len(table),'necklaces',len(unique),'nonmatches',sum(len(y)!=1 for y in unique.values()),'leaks',common)
    print('max cost discrepancy',max(g['span'] for g in groups))
    print('holdout',[(t['code'],t['words']) for t in groups if any(len(w)>5 for w in t['words'])])
    Path('results/quotient.json').write_text(json.dumps(dict(iterations=n,flags=len(L),states=int(L.max()+1),groups=groups),indent=1)+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else 'results/stacks.jsonl')
