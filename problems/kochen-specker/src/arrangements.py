"""Small-range independent lexicographic assembly of the connected lists."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import struct,sys
raw=Path('scratch/basis26')
files=[tuple(map(int,l.split()[:3])) for l in Path('cert/basis26.sha256').read_text().splitlines()]

@lru_cache(maxsize=12)
def contents(n,t):
    return (raw/f'b{n}_{t}.bin').read_bytes()

def pieces(n,t,lower=(0,0,0)):
    if n==t==0:
        yield []
        return
    for a,b,c in files:
        if (a,b)<lower[:2] or a>n or b>t or (a==n)!=(b==t):continue
        if a<n and (2*a>n or not 2*(t-b)+3<=3*(n-a)):continue
        for i in range(lower[2] if (a,b)==lower[:2] else 0,c):
            for rest in pieces(n-a,t-b,(a,b,i)):
                yield [(a,b,i)]+rest

def load(parts,order=True):
    B=[];base=0
    for n,t,i in (sorted(parts,key=lambda q:q[0]==3) if order else parts):
        buf=contents(n,t)
        for a in struct.unpack_from('<%dH'%t,buf,2*i*t):
            B.append(tuple(base+((a>>shift)&31) for shift in (0,5,10)))
        base+=n
    return B

def main(n,t):
    types=Counter()
    for i,L in enumerate(pieces(n,t),1):
        B=load(L)
        h=Counter(z for f in B for z in f)
        key=(tuple(u for u,b,a in L),tuple(sorted(Counter(h.values()).items())))
        types[key]+=1
        if i in map(int,sys.argv[3:]):
            print(i,L,'shared',sorted((k,s) for k,s in h.items() if s>1))
            print(B)
    print('rows',i,'types',len(types))
if __name__=='__main__':main(*map(int,sys.argv[1:3]))
