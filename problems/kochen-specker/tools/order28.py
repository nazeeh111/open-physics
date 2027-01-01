"""Exact geometry for the 28-ray stream. This checker uses no SAT or graph library."""
from check import *
from sign_check import sign_check
from chart_check import verify_chart
from math import comb
import gzip,lzma,functools,struct

src=Path('ref/sources/data_order28_candidates.g6')
def records():
    data=src.read_bytes()
    assert hashlib.sha256(data).hexdigest()=='06de20bd8a5551fd5c784ae271e9b1f2ecdeb7c4a62b8c1abe811dcee6586edc'
    blob=src.with_suffix('.g6.gz').read_bytes()
    assert hashlib.sha256(blob).hexdigest()=='a007f23b6886f70efe8db13c5dbf10ea3e86e34f19be4f9341028f131e9edef3'
    assert data==gzip.decompress(blob)
    lines=data.splitlines()
    assert len(lines)==153991 and all(len(r)==64 and r[0]==91 for r in lines)
    return lines

def scalar(x,y):
    if x>y:x,y=y,x
    assert 0<=x<y<28
    return 1<<(1+y*(y-1)//2+x)
def determinant(i,j,k):
    a,b,c=sorted((i,j,k))
    assert 0<=a<b<c<28
    idx=1+comb(28,2)+comb(c,3)+comb(b,2)+a
    return (1<<idx) | int((i,j,k) in ((a,c,b),(b,a,c),(c,b,a)))
@functools.lru_cache(maxsize=40000)
def fact(w):
    p,q,r,s=w>>15,(w>>10)&31,(w>>5)&31,w&31
    assert 0<=w<1<<20 and len({p,q,r,s})==4
    return (p,q,r,s,determinant(p,q,r)^determinant(q,r,s)^scalar(p,s))

@functools.lru_cache(maxsize=None)
def edgepos(i,j):
    if i>j:i,j=j,i
    f=j*(j-1)//2+i
    return 1+f//6,32>>(f%6)
# graph6 at n=28 has exactly 378 bits, with no padding.
def parity(row,words):
    check=0
    for w in words:
        p,q,r,s,mask=fact(w)
        for a,b in ((p,q),(q,r),(r,s)):
            at,m=edgepos(a,b)
            assert (row[at]-63)&m
        check^=mask
    assert check==1
def extra(g,mode,p):
    if mode=='S':sign_check(g,p)
    elif mode=='X':verify_chart(g,p)
    else:geometry(g,mode,p)
def check28(alt=False):
    cases=records()
    stats=Counter()
    if alt:
        with lzma.open('cert/order28/all.jsonl.xz','rt') as stream:
            for i,row in enumerate(cases,1):
                j,k,p=json.loads(stream.readline())
                assert i==j
                extra(decode(row),k,p)
                stats[k]+=1
                if i%5000==0:print('direct',i,dict(stats),flush=True)
            assert not stream.read()
    else:
        with gzip.open('cert/order28/path.gz','rb') as proof,lzma.open('cert/order28/residual.jsonl.xz','rt') as stream:
            residual=0
            for i,row in enumerate(cases,1):
                assert min(row[1:])>=63 and max(row[1:])<=126
                count=struct.unpack('<H',proof.read(2))[0]
                if count:
                    words=struct.unpack('<%dI'%count,proof.read(4*count))
                    parity(row,words)
                    stats['XOR']+=1
                else:
                    residual+=1
                    j,k,p=json.loads(stream.readline())
                    assert j==residual
                    extra(decode(row),k,p)
                    stats[k]+=1
                if i%10000==0:print('path',i,dict(stats),flush=True)
            assert not proof.read() and not stream.read()
    print('END',sum(stats.values()),'geometric exclusion proofs verified',dict(stats))
if __name__=='__main__':check28('--all' in sys.argv)
