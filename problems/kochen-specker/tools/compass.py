"""Independently count and verify every parameter row for the private-pole proof."""
import math,sys,json,hashlib,lzma,subprocess,re
from pathlib import Path
from itertools import combinations,product,combinations_with_replacement
from collections import Counter
from check import geometry
if not __debug__:raise SystemExit('Enable assertions.')
def layouts(s):
    # Equivalent angular order with a whole quadrant of width 16.
    order=[16*(i%4)+max(0,i-s+1) for i in range(15)]
    choose=[]
    for t in combinations(range(15),3):
        v=sorted(order[i] for i in t)
        if all(16<y-x<32 for x,y in zip(v,v[1:]+[v[0]+64])):
            choose.append(t)
    def rec(todo):
        if not todo:yield frozenset();return
        last=max(todo)
        for t in choose:
            if last in t and set(t)<=todo:
                for u in rec(todo-set(t)):yield u|{t}
    return set(rec(set(range(15))))
def subsets(q):
    for r in range(len(q)+1):yield from combinations(q,r)
def diameters(s,merge,i):
    nodes={r for r in range(s-merge) if r%2==i}
    edges=[(x,y) for x,y in combinations(sorted(nodes),2) if (x-y)%4]
    for matching in subsets(edges):
        used={x for e in matching for x in e}
        if len(used)!=2*len(matching):continue
        for single in subsets(sorted(nodes-used)):
            claims=tuple(sorted(list(matching)+[(x,-1) for x in single]))
            for full in range(int(not nodes),7):
                yield (full,claims),len(single)+2*full
def schemes(s,merge):
    out=set()
    a=list(diameters(s,merge,0));c=list(diameters(s,merge,1))
    for (left,u),(right,v) in product(a,c):
        for k in range(5):
            start=18-merge+u+v+k
            if start+2*k>30:continue
            for loads in combinations_with_replacement(range(1,7),k):
                n=start+2*sum(loads)
                if n in (29,30):
                    out.add((n,loads[::-1],left,right))
    return out
def parse(data):
    lines=iter(data.decode('ascii').splitlines());total=0
    pairs={(i,0) for i in range(6)}|{(5,1)}
    counts=[]
    for line in lines:
        s,dup,nrow,ncase=map(int,line.split())
        pairs.remove((s,dup))
        part=layouts(s)
        assert nrow==len(part)
        for _ in range(nrow):
            z=list(map(int,next(lines).split()))
            assert len(z)==30
            assert z[:15]==[100*(i%4)+max(0,i-s+1) for i in range(15)]
            assert sorted(z[15:])==list(range(15))
            part.remove(frozenset(tuple(sorted(z[i:i+3])) for i in range(15,30,3)))
        assert not part
        plan=schemes(s,dup);assert len(plan)==ncase
        cost=0
        for _ in range(ncase):
            v=iter(map(int,next(lines).split()))
            n=next(v);k=next(v)
            assert 0<=k<=4
            weight=tuple(next(v) for _ in range(k))
            groups=[]
            for i in range(2):
                extra=next(v);p=next(v)
                assert 0<=p<=3
                groups.append((extra,tuple(sorted((next(v),next(v)) for _ in range(p)))))
            assert not list(v)
            plan.remove((n,weight,*groups))
            ways=math.perm(15-s,k)
            for size in Counter(weight).values():ways//=math.factorial(size)
            cost+=ways*nrow
        assert not plan
        counts.append(cost)
        print(s,dup,nrow,'partitions',ncase,'plans',cost,'layouts',flush=True)
        total+=cost
    assert not pairs and total==5858903
    print('Total',total,'canonical input SHA256',hashlib.sha256(data).hexdigest(),flush=True)
    return total
def read(data,trace,offset=0,step=1):
    n=parse(data)
    d=hashlib.sha256(trace.read_bytes()).hexdigest()
    q=subprocess.run(['scratch/azimuth',str(offset),str(step),trace],input=data,capture_output=True,check=True)
    log=q.stderr.decode().splitlines()
    assert hashlib.sha256(trace.read_bytes()).hexdigest()==d
    summary=log[-1]
    m=re.fullmatch(r'END (\d+) roots (\d+) checked (\d+) words (\d+) markings (\d+) conflicts (\d+) graphs',summary)
    assert m
    u,k,w,a,e,g=map(int,m.groups())
    assert u==n and k==len(range(offset,n,step)) and w==a+e+g and g==len(q.stdout.splitlines())
    print(summary,flush=True)
    print('Trace SHA256',d,'output SHA256',hashlib.sha256(q.stdout).hexdigest(),flush=True)
    return q.stdout
def verify(raw,pf):
    cnt=Counter();interval=[]
    with lzma.open(pf,'rt') as proofs:
        for j,line in enumerate(raw.decode().splitlines(),1):
            tag,root,n,t,*g=line.split()
            n=int(n)
            assert tag=='R' and n in (29,30) and len(g)==n
            G=[{i for i in range(n) if (int(v)>>i)&1} for v in g]
            assert all(i not in a and all(i in G[v] for v in a) for i,a in enumerate(G))
            assert 6*int(t)==sum(len(a&G[v]) for a in G for v in a)
            idx,mode,details=json.loads(proofs.readline())
            assert idx==j
            if mode=='I':
                from eq20 import instructions
                interval.append('30 '+' '.join(g+['0']*(30-n))+'\n')
                interval.extend(instructions(details))
            else:geometry(G,mode,details)
            cnt[mode]+=1
        assert not proofs.read()
    if interval:
        r=subprocess.run(['scratch/cosines30'],input=''.join(interval),text=True,check=True,capture_output=True)
        assert not r.stderr and re.fullmatch(str(cnt['I'])+r' cases checked with \d+ interval leaves\n',r.stdout)
        print(r.stdout,end='')
    print('All geometric exclusions verified',dict(cnt),flush=True)
if __name__=='__main__':
    if len(sys.argv)==2:
        parse(Path(sys.argv[1]).read_bytes())
    else:
        assert len(sys.argv)==1
        d=Path('cert/turn')
        v=read((d/'parameters.txt').read_bytes(),d/'proof.gz')
        verify(v,d/'leaves.xz')
