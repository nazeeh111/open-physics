from graphs import *
from collections import Counter
from hashlib import sha256
D=Path('ref/ks/robot-research/data')
files=[Path('ref/library/libstarstar.txt'),D/'order25/unemb.txt',D/'library/libE.txt',D/'library/libE_lazyonly.txt',D/'library/libx.txt',D/'symmetric/unemb-z3.txt',Path('ref/library/min.g6')]
def catalogue():
    for p in files:
        stats=Counter()
        s=p.read_bytes()
        for i,line in enumerate(s.decode().splitlines(),1):
            if p.suffix=='.g6' or p.name=='unemb-z3.txt':A=g6(line)
            else:
                n,e,*edges=line.split();n=int(n);A=[0]*n
                assert len(edges)==int(e),(p,i)
                for item in edges:
                    u,v=map(int,item.split('-'));assert 0<=u<n and 0<=v<n and u!=v
                    A[u]|=1<<v;A[v]|=1<<u
                assert len(pairs(A))==int(e)
            stats[len(A)]+=1
            yield p.name,i,encode(A)
        print(str(p),sha256(s).hexdigest(),sum(stats.values()),sorted(stats.items()),flush=True)
if __name__=='__main__':
    with open('ref/library/recovered.tsv','w') as f:
        for a,b,c in catalogue():print(a,b,c,sep='\t',file=f)
