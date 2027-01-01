"""Small graph operations. Vertices are 0-based, each adjacency row an integer."""
from itertools import combinations, product
from math import gcd
from pathlib import Path
def bits(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x-=y
def pairs(A):
    return [(a,b) for b,m in enumerate(A) for a in bits(m&((1<<b)-1))]
def triangles(A):
    return [(a,b,c) for b,c in pairs(A) for a in bits(A[b]&A[c]&((1<<b)-1))]
def g6(s):
    n=ord(s[0])-63
    assert 0<n<63 and len(s)==1+(n*(n-1)+11)//12
    data=[ord(c)-63 for c in s[1:]]
    assert all(0<=d<64 for d in data)
    A=[0]*n
    k=0
    for j in range(n):
        for i in range(j):
            if data[k//6]&(32>>(k%6)):
                A[i]|=1<<j
                A[j]|=1<<i
            k+=1
    assert k%6==0 or not data[-1]&((1<<(6-k%6))-1)
    return A
def encode(A):
    L=[int(bool(A[i]>>j&1)) for i in range(len(A)) for j in range(i)]
    L+=[0]*(-len(L)%6)
    return chr(63+len(A))+''.join(chr(63+sum(v<<(5-k) for k,v in enumerate(L[i:i+6]))) for i in range(0,len(L),6))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def rays(maxabs,norms=None):
    for r in product(range(-maxabs,maxabs+1),repeat=3):
        if gcd(*r)==1 and next(x for x in r if x)>0 and (norms is None or dot(r,r) in norms): yield r
def graph(V):
    return [sum(1<<k for k,w in enumerate(V) if not dot(v,w)) for v in V]
def color(A,verts=None,proof=False):
    """Exact independent triangle transversal by branching on a missed triangle."""
    if verts is None: verts=(1<<len(A))-1
    T=[(1<<i)|(1<<j)|(1<<k) for i,j,k in triangles(A) if (verts>>i)&(verts>>j)&(verts>>k)&1]
    T.sort(key=lambda m:-sum((A[i]&verts).bit_count()**2 for i in bits(m)))
    def solve(on,off):
        best=4
        options=0
        for t in T:
            if not on&t:
                left=t&~off
                l=left.bit_count()
                if not l: return (None,[t])
                if l<best: options=left; best=l; pick=t
        if not options: return (on,None)
        sub=[]
        for i in bits(options):
            s,p=solve(on|(1<<i),off|A[i])
            if s is not None: return (s,None)
            if proof:sub.append(p)
        return (None,[pick]+sub if proof else None)
    r=solve(0,0)
    return r if proof else r[0]
def readcases():
    for n in (25,26,27):
        for i,s in enumerate(Path(f'ref/sources/data_order{n}_candidates.g6').read_text().splitlines()):
            yield n,i+1,s
