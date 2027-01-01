"""Read the forced-one exclusion through 22, omitting all optional shortcuts."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import json,hashlib,subprocess,sys,re
from check import geometry
from replay import inventory,euler,digest,InventoryHash
if not __debug__:raise SystemExit("Enable assertions.")
HOME=Path('cert/one')
def witness():
    # Independent integer reconstruction of the upper example found in H.
    def primitive(x,y,z):
        import math
        return math.gcd(x,y,z)==1 and next(a for a in (x,y,z) if a)>0
    V=[(x,y,z) for x in range(3) for y in range(-2,3) for z in range(-2,3) if primitive(x,y,z)]
    W=[p for j,p in enumerate(V) if 62057566817821>>j&1]
    assert len(V)==49 and len(W)==25 and W[0]==(0,0,1)
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    E=[{i,j} for i,j in combinations(range(25),2) if not dot(W[i],W[j])]
    B=[set(w) for w in combinations(range(25),3) if all(set(q) in E for q in combinations(w,2))]
    assert len(E)==54 and len(B)==14 and set.union(*B)==set(range(25))
    def lists(marked):
        t=next((t for t in B if not marked&t),None)
        if t is None:yield marked;return
        for q in t:
            if all(dot(W[q],W[j]) for j in marked):yield from lists(marked|{q})
    choices=list(lists(set()))
    assert len(choices)==8 and set.intersection(*choices)=={0}
    print("25 rays in H, 54 pairs, 14 bases. All eight colourings mark (0,0,1).",flush=True)
def products(raw):
    proofs=HOME/'p22.jsonl'
    rows=raw.decode().splitlines()
    assert len(rows)==18
    with proofs.open() as f:
        for j,line in enumerate(rows,1):
            tag,p,kind,n,t,index,*adj=line.split()
            assert (tag,kind,n,t)==('A','C','22','14') and 0<=int(p)<22 and 0<int(index)<=1447078
            assert len(adj)==22 and all(0<int(a,16)<1<<22 for a in adj)
            G=[{v for v in range(22) if int(a,16)>>v&1} for a in adj]
            assert all(i not in g and all(i in G[k] for k in g) for i,g in enumerate(G))
            assert all(len(a&b)<=1 for a,b in combinations(G,2))
            assert sum(len(g&G[v]) for g in G for v in g)==6*int(t)
            k,proof=json.loads(f.readline())
            assert k==j
            geometry(G,'P',proof)
        assert f.read()==''
    print("All 18 rows excluded by products. SHA256",hashlib.sha256(raw).hexdigest(),digest(proofs),flush=True)
def jobs():
    yield 21,9,20,'r21','scratch/alwaysread'
    for lo,hi in ((9,9),(10,10),(11,11),(12,21)):
        yield 22,lo,hi,f'price22-{lo}-{hi}-0-1','scratch/readprice'
def verify():
    census=euler(inventory(),26)
    surviving=bytearray()
    totals=Counter()
    for n,lo,hi,tag,exe in jobs():
        path=HOME/(tag+'.gz');before=digest(path)
        p=subprocess.run([exe,str(n),str(lo),str(hi),'0','1',path],capture_output=True,check=True)
        assert before==digest(path)
        log=p.stderr.decode().splitlines()
        assert log[0]=='Basis inventory '+InventoryHash
        fields=re.fullmatch(r'END (\d+) positions (\d+) roots (\d+) checked (\d+) words (\d+) early (\d+) signs (\d+) angle (\d+) markings (\d+) degree (\d+) order (\d+) graphs (\d+) holes 0',log[-1])
        assert fields
        number,count,roots,checked,words,early,signs,ang,m,d,o,g=map(int,fields.groups())
        assert number==n and count==sum(census[n,t] for t in range(lo,hi+1))
        assert roots==checked>=count and words==early+signs+ang+m+d+o+g
        assert g==len(p.stdout.splitlines())
        if tag=='price22-12-21-0-1':
            assert p.stdout==path.with_suffix('.txt').read_bytes()
        else:assert not p.stdout
        surviving.extend(p.stdout)
        totals.update(positions=count,roots=roots,words=words,graphs=g)
        print(tag,before,log[-1],flush=True)
    products(surviving)
    print("All cases through 22",dict(totals))
if __name__=='__main__':
    witness()
    if sys.argv[1:]==['--geometry']:products((HOME/'price22-12-21-0-1.txt').read_bytes())
    else:
        assert len(sys.argv)==1
        verify()
