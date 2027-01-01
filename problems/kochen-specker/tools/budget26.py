"""Check coverage of the 21 surviving 26-ray arrangements, then replay the proofs.

No prescreened order-26 input is needed. The arrangement labels are only
for convenient identification. The signatures determine coverage.
"""
from collections import Counter
from pathlib import Path
from itertools import combinations
import json,subprocess,sys,hashlib,gzip
from eleven import arrangements,profile,canonical,options,scores
if not __debug__:raise SystemExit('Use assertions.')
base=Path('cert/budget26')
def signature(B):
    k=Counter(i for t in B for i in t)
    shared=[v for v in sorted(k) if k[v]==2]
    assert len(shared)==7 and len(k)==26 and set(k.values())=={1,2}
    g=[set() for _ in shared]
    for t in B:
        for i,j in combinations(t,2):
            if k[i]==k[j]==2:
                a,b=map(shared.index,(i,j))
                assert b not in g[a];g[a].add(b);g[b].add(a)
    # Shared triangles must be the triples themselves.
    for i,j,h in combinations(range(7),3):
        if i in g[j] and j in g[h] and i in g[h]:
            assert {shared[i],shared[j],shared[h]} in list(map(set,B))
    return canonical(g,(2,)*7)
def inputs():
    prices=list(map(tuple,json.loads(Path('cert/prices.json').read_text())))
    rows=list(arrangements(26))
    keep=scores(list(map(profile,rows)),prices)
    types={signature(B) for B,w in zip(rows,keep) if w>=10**9}
    assert len(rows)==223 and len(types)==21
    jobs={}
    for label,masks,w in json.loads(Path('cert/eleven26.json').read_text()):
        assert type(label)==int and label>0 and label not in jobs
        assert len(masks)==11 and all(type(x)==int and 0<x<1<<26 and x.bit_count()==3 for x in masks)
        assert len(w)==12 and all(type(v)==int and abs(v)<=30000000 for v in w) and min(w[3:])>=0
        B=[[j for j in range(26) if x>>j&1]for x in masks]
        assert all((x&y).bit_count()<=1 for x,y in combinations(masks,2))
        assert set.union(*map(set,B))==set(range(26))
        types.remove(signature(B))
        single=[t for t in masks if sum(bool(q&t) for q in masks)==1]
        assert single==[7<<(3*i) for i in range(len(single))] and masks[:len(single)]==single
        move=3*len(single)
        out=[tuple(sorted((i-move)%26 for i in t)) for t in B]
        k=Counter(v for t in out for v in t)
        producer=[' '.join(str(a+32*b+1024*c)for a,b,c in B)]
        for i in range(26):
            a=sum(k[v]-1 for t in out if i in t for v in t if i!=v)
            hit=int(any(i in t and all(k[v]==2 for v in t) for t in out))
            choices=[(r,b,c) for r,b,c in options((k[i],a,a,hit)) if not r[2]]
            producer.append(str(len(choices)))
            for (r,s,_),b,c in choices:
                price=c*1000+w[0]*(r if k[i]==2 else -s)
                for h,x in enumerate((r,s),1):
                    price+=x*(-w[k[i]*3+h-1] if b==4 else w[h*3+k[i]-1])
                producer.append(f'{r} {s} {b} {price}')
        reader=[sum(1<<i for i in t) for t in out]+[w[0],w[3],w[4],w[6],w[7]]
        jobs[label]=(('\n'.join(producer)+'\n').encode(),(' '.join(map(str,reader))+'\n').encode())
    assert not types and len(jobs)==21
    return jobs
def tree_hash(i):
    expected=json.loads(Path("cert/budget26.json").read_text())[str(i)]
    h=hashlib.sha256()
    size=0
    with gzip.open(base/f"{i}.gz",'rb') as source:
        while block:=source.read(1048576):
            size+=len(block)
            h.update(block)
    assert [size,h.hexdigest()]==[4*expected[0],expected[1]]
    return expected[0]

def verify(i,params):
    path=base/f'{i}.gz'
    h=hashlib.sha256(path.read_bytes()).digest()
    v=subprocess.run(['scratch/budgetread',path],input=params,check=True,capture_output=True)
    info=v.stdout.decode().split()
    assert not v.stderr and len(info)==6 and info[0]=='PASS'
    total,major,parity,frame,mark=map(int,info[1:])
    assert total==major+parity+frame+mark and total>0 and tree_hash(i)==total
    assert hashlib.sha256(path.read_bytes()).digest()==h
    print(i,total,'words',major,'angular',parity,'sign',frame,'frame',mark,'branch',flush=True)
    return total
if __name__=='__main__':
    jobs=inputs()
    print('All',len(jobs),'surviving arrangements matched once.',flush=True)
    ids=list(map(int,sys.argv[1:]))
    n=sum(verify(i,jobs[i][1])for i in ids or jobs)
    if ids:print('Only selected proofs checked',ids,n,'words.')
    else:print('All 21 proofs verified.',n,'words.')
