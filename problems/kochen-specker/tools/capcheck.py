"""Check rational upper bounds on cap costs for supplied graph6 files.
Enumerate all independent sets containing the specified vertex directly.
No LP code is used.
"""
from pathlib import Path
from itertools import combinations
import sys,json,hashlib
from collections import Counter
from check import decode
from shares import one,two,t,S
if not __debug__:raise SystemExit("Enable assertions.")
def charges(n,g,weights,pole):
    P={pole};ans=Counter()
    def visit(free):
        if not free:
            value=sum(w for F,K,w in weights if not P&F and K<=P)
            ans[value]+=1
            return
        x=next(iter(free))
        rest=free-{x}
        visit(rest)
        P.add(x)
        visit(rest-g[x])
        P.remove(x)
    visit(set(range(n))-P-g[pole])
    return min(ans),sum(ans.values())
def check(row,r):
    # Each entry names actual basis and neighbour indices by a bit mask.
    g=decode(row);n=len(g)
    v=range(n)
    def unpack(mask):
        assert type(mask)==int and 0<=mask<1<<n
        return {i for i in v if (mask>>i)&1}
    B={frozenset(t) for t in combinations(v,3) if all(i in g[j] for i,j in combinations(t,2))}
    index,pole,den,weights=r
    assert type(pole)==type(den)==int and 0<=pole<n and den>0
    terms=[];price=0;counts=Counter()
    for base,choice,k in weights:
        F,H=unpack(base),unpack(choice)
        assert F in B and not F&H and 0<=len(H)<=2 and type(k)==int and k>0
        assert all(g[j]&F for j in H)
        if len(H)==2:
            i,j=sorted(H)
            assert any(x!=y for x in F&g[i] for y in F&g[j])
        price+=(121321,50715,22378)[len(H)]*k
        counts[len(H)]+=k
        terms.append((F,H,k))
    assert price<292893*den
    minimum,total=charges(n,g,terms,pole)
    assert minimum>=den
    return pole,len(B),price,den,total,tuple(counts[j] for j in range(3))
def verify(path,proof,digest,expected=None):
    data=path.read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    rows=data.splitlines();seen=set();total=0
    for line in proof.read_text().splitlines():
        c=json.loads(line)
        j=c[0];assert type(j)==int and j not in seen and 1<=j<=len(rows)
        seen.add(j)
        v,T,cost,d,tests,buckets=check(rows[j-1].split()[0],c)
        total+=tests
        print(j,'pole',v,'bases',T,'terms',buckets,'cost',cost,'/',d*10**6,'independent sets',tests,flush=True)
    assert seen==(set(range(1,len(rows)+1)) if expected is None else expected)
    print('Verified',len(seen),'rows with',total,'independent sets from',path,flush=True)
if __name__=='__main__':
    assert one().h*10**6<50715*S and two().h*10**6<22378*S
    assert (1-t).l*10**6>292893*S and (1-3*(1-t)).h*10**6<121321*S
    base=Path('cert/caps')
    verify(Path('scratch/cap-hard.g6'),base/'nine.jsonl','01ce5595fef6d79404fc11a5648b4ab7248e97c373d313b8d88209d5f6be8039')

    verify(Path('scratch/three-numbers.g6'),base/'thirtynine.jsonl','829df4f068bc732dab45674061801ba551666b3d6ca86c472381fd2189336484',set(range(1,40)))
    verify(Path('scratch/two-branches.g6'),base/'shared.jsonl','21cdf84aea9e2308686a3988b072c58db884eb638dc02f5e87f73d01119c7fc3')
