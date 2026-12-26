"""An integer check on three copies. Read literal vectors on physical
basis triples. No basis change, eigenvalue routine, or floating point
arithmetic is needed.
"""
import json,gzip
from itertools import permutations,product
from collections import Counter
from pathlib import Path
def need(p):
    if not p:raise ValueError("invalid certificate")
charge=[i.bit_count()%3 for i in range(128)]
spread=[sum(((i>>j)&1)<<(6*j)for j in range(7))for i in range(128)]
letters=[i for i in range(64)if (i&7).bit_count()==(i>>3).bit_count()]
LIMIT=1<<60
tag=[LIMIT]*64
for i,q in enumerate(letters):tag[q]=8**i
pair=[tag[w%64]+tag[w//64]for w in range(4096)]
def ID(t):
    return pair[t&4095]+pair[(t>>12)&4095]+pair[(t>>24)&4095]+tag[t>>36]
def poly(u):return sum(spread[a]<<i for i,a in enumerate(u))
def unpack(z):
    v=[]
    for q in letters:
        v.extend([q]*(z%8));z//=8
    need(len(v)==7 and z==0)
    return tuple(sum(((w>>i)&1)<<j for j,w in enumerate(v))for i in range(6))
PERM=list(permutations(range(3)))
def orbit(z):
    t=unpack(z)
    c=tuple(charge[x]for x in t)
    if c[0:3]!=c[3:6] or 1 in c:return None
    a=set()
    for p in PERM:
        u=tuple(t[j] for j in p)
        for q in PERM:
            if any(j!=k and (c[j]!=0 or c[k]!=0)for j,k in zip(p,q)):continue
            v=tuple(t[j+3]for j in q)
            a.add(ID(poly(u+v)));a.add(ID(poly(v+u)))
    need(z in a)
    return a
def orbit_sum(R):
    D={}
    for z,c in R.items():
        if z>=LIMIT or z in D or not c:continue
        Q=orbit(z)
        if Q is None:D[z]=None
        else:
            m=min(Q)
            for k in Q:D[k]=m
    U=Counter()
    for z,c in R.items():
        if c and D.get(z)is not None:U[D[z]]+=c
    return U
def equality(R,label,w):
    kind,*a=label
    if kind in ['hole','diag','det']:
        t=a[:6]
        need(all(0<=x<128 for x in t))
        if kind=='det':
            need(all(charge[x]==2 for x in t))
            for p in PERM:
                h=sum(y<x for j,x in enumerate(p)for y in p[j+1:])
                R[ID(poly(t[:3]+[t[3+j]for j in p]))]+=(-1)**h*w
            return
        i=a[6]
        need(i in range(3)and charge[t[i]]==2)
        if kind=='hole':
            need(t[i]^t[i+3]==127)
            R[ID(poly(t))]+=w
        else:
            need(t[i]==t[i+3])
            R[ID(poly(t))]+=w
            t[i]^=127;t[i+3]^=127
            R[ID(poly(t))]-=w
        return
    k,i,j,x,z,r,s=a
    need(k in range(3)and 0<=i<2**k and 0<=j<2**k)
    need(all(0<=v<128 for v in (x,r,z,s)))
    m=spread[x];n=spread[z];C=(spread[r]<<2)+(spread[s]<<5)
    if kind=='P':
        need(k==0)
        R[ID(2*m+16*n+C)]+=18*w
    for u in range(0,128,1<<k):
        b=spread[u+i];c=spread[u+j]
        y=ID(c+2*m+8*b+16*n+C)
        if kind=='K':
            R[ID(m+2*c+8*b+16*n+C)]+=3*w
            R[y]-=w
        elif kind=='T':R[y]+=(3*(charge[u+j]==0)-1)*w
        elif kind=='P':
            if charge[u+j]==0:R[y]-=w
        else:raise ValueError(kind)
def quadratic(R,typ,V,w):
    need(typ in ('o','v','r','t')and w>0 and V)
    for x,y,z,a in V:
        need(all(0<=j<128 for j in (x,y,z))and isinstance(a,int))
        if typ=='r':need(charge[x]==charge[z]==2)
    for t,C in ([('t',2),('v',-1)]if typ=='r'else [(typ,1)]):
        l,r={'o':(4,32),'t':(32,4),'v':(8,4)}[t]
        p=32 if t=='v' else 8
        col=[(p*spread[x]+16*spread[y]+r*spread[z],a)for x,y,z,a in V]
        for x,y,z,a in V:
            b=spread[x]+2*spread[y]+l*spread[z];h=C*w*a
            for u,g in col:R[ID(u+b)]+=h*g
def check(path):
    src=Path(path)
    body=src.read_bytes()
    data=json.loads(gzip.decompress(body)if src.suffix==".gz" else body)
    R=Counter()
    D=data['constant'];need(isinstance(D,int) and D>0)
    R[ID(0)]=D
    for label,a in data['rows']:
        need(isinstance(a,int))
        equality(R,label,a)
    print('linear',len(data['rows']),len(R),flush=True)
    for i,(t,V,w) in enumerate(data['tests']):
        need(isinstance(w,int))
        quadratic(R,t,V,w)
    print('forms',len(data['tests']),len(R),flush=True)
    r=orbit_sum(R);L=sum(abs(y)for y in r.values())
    gap=D-18**3*L
    print('classes',len(r),'L1',L,'denominator',D,'margin',gap,flush=True)
    need(gap>0)
    return r
if __name__=='__main__':
    import sys
    check(sys.argv[1])
