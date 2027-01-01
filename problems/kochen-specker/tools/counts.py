"""Cross-check the partition logs and use a logarithmic derivative for components."""
from pathlib import Path
from collections import Counter
import hashlib,re,sys
if not __debug__:raise SystemExit("Assertions must be enabled.")
def parse(data,n):
    result={}
    for ln in data.splitlines():
        kind,v,t,c=ln.split()
        v,t,c=int(v),int(t),int(c)
        assert kind=='C' and 3<=v<=n and 1<=t<=v and c>0 and (v,t) not in result
        result[v,t]=c
    return Counter(result)
def census(n,depth,parts,folder=None):
    root=folder or Path(f'results/run{n}_{depth}_{parts}_30')
    assert {f.stem for f in root.glob('*.txt')}=={str(i) for i in range(parts)}
    assert not list(root.glob('*.running')) and not list(root.glob('*.ready'))
    total=Counter();totals=[];hashes=hashlib.sha256()
    token=(root/'program.sha256').read_text().strip()
    assert len(token)==64
    for i in range(parts):
        raw=(root/f'{i}.txt').read_bytes()
        hashes.update(str(i).encode()+b' '+raw)
        piece=parse(raw.decode(),n)
        log=(root/f'{i}.log').read_text().splitlines()
        r=re.fullmatch(r'[0-9.]+s calls=(\d+) tested=(\d+) IR=(\d+) roots=(\d+)',log[-1])
        assert r
        calls,tested,backtrack,roots=map(int,r.groups())
        assert tested>=calls-1
        totals.append((i,calls,sum(piece.values()),roots,piece))
        total.update(piece)
    lower=sum(c for (m,t),c in total.items() if t<depth)
    above=sum(c for (m,t),c in total.items() if t==depth)
    for i,calls,local,roots,piece in totals:
        assert calls==local+(lower if i else 0) and roots==above
        assert sum(c for (m,t),c in piece.items() if t<depth)==(0 if i else lower)
        assert sum(c for (m,t),c in piece.items() if t==depth)==len(range(i,roots,parts))
    print(f'order {n}, {parts} partitions, {above} subtrees, {sum(total.values())} connected records through this order')
    print('partition digest',hashes.hexdigest())
    return total
def restrict(C,n):
    return Counter({(v,t):c for (v,t),c in C.items() if v<=n})
def euler(C,n):
    result=Counter({(0,0):1})
    for v in range(1,n+1):
        for t in range(1,v+1):
            Y=0
            for (a,b),c in C.items():
                for m in range(1,1+min(v//a,t//b)):
                    Y+=a*c*result[v-m*a,t-m*b]
            assert Y%v==0
            if Y:result[v,t]=Y//v
    return result
if __name__=='__main__':
    m=int(sys.argv[1]) if len(sys.argv)>1 else 27
    assert m in (27,28)
    C=census(27,8,64)
    for order in [23,24,25]:
        assert restrict(C,order)==parse(Path(f'results/c{order}.txt').read_text(),order)
    for order in [25,26]:
        p=Path(f'results/store{order}.txt')
        if p.is_file() and p.stat().st_size:
            assert restrict(C,order)==parse(p.read_text(),order)
    if m==28:
        B=census(28,12,256)
        assert restrict(B,27)==C
        C=B
    result=euler(C,m)
    published=Path('cert/roots27.txt').read_text().splitlines()
    for v in range(3,m+1):
        data=sorted((j,c) for (n,j),c in result.items() if n==v)
        line=' '.join([str(v),str(sum(c for j,c in data))]+[f'{t}={c}' for t,c in data])
        if v<=27:assert line==published[v-3].strip()
        print(line)
    if m==28:
        assert [result[28,t] for t in range(10,15)]==[3,46,1007,27473,644561]
