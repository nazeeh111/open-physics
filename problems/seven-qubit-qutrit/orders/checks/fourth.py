"""Check an integer certificate for coefficients (1,1,1,1,2,2,2)
and logical exponents (0,1,3). Work on actual amplitude triples.
"""
from collections import Counter
from itertools import permutations,product
from functools import cache
from pathlib import Path
import json,gzip
def need(v):
    if not v:raise ValueError('invalid case or integer certificate')
def exp(x):return ((x&15).bit_count()+2*(x>>4).bit_count())%4
c=list(map(exp,range(128)))
S=[x for x in range(128)if c[x]==0]
bit=[sum(((j>>i)&1)<<(6*i)for i in range(7))for j in range(128)]
def triple(a,b,z):return bit[a]+2*bit[b]+4*bit[z]
# Spectator half turns may be complemented at two positions.
# Use a representative of each pair of complementary letters, and
# the parity of the replacements. On the quarter turns one may flip
# all four positions at once.
def balanced(q):return (q&7).bit_count()==(q>>3).bit_count()
letter=[q for q in range(64)if balanced(q)]
small=[t for t in letter if t<32]
tag=[8**letter.index(q)if q in letter else 0 for q in range(64)]
low=[4**small.index(min(q,63-q))if q in letter else 0 for q in range(64)]
@cache
def left(w):
    v=[w>>(6*i)&63 for i in range(4)]
    if any(not tag[q]for q in v):return -1
    return min(sum(tag[q]for q in v),sum(tag[63-q]for q in v))
@cache
def right(w):
    v=[w>>(6*i)&63 for i in range(3)]
    if any(not low[q]for q in v):return -1
    return 2*sum(low[q]for q in v)+sum(q>31 for q in v)%2
def key(w):
    a=left(w&0xffffff);b=right(w>>24)
    if min(a,b)<0:return -1
    return (a<<21)+b
def expanded(k):
    R,T=k>>21,(k>>1)&0xfffff
    L=[q for i,q in enumerate(letter)for _ in range(R>>(3*i)&7)]
    W=[q for i,q in enumerate(small)for _ in range(T>>(2*i)&3)]
    need(len(L)==4 and len(W)==3)
    if k&1:W[0]=63-W[0]
    return tuple(sum(((s>>j)&1)<<i for i,s in enumerate(L+W))for j in range(6))
def collapse(A):
    D={};R=Counter()
    for k,v in A.items():
        if k<0 or not v:continue
        if k not in D:
            u=expanded(k)
            # Equal charge multisets give genuine entries of P tensor cubed.
            a=sorted(c[i]for i in u[:3])
            need(2 not in a and a==sorted(c[i]for i in u[3:]))
            r=set(map(lambda t:triple(*t),permutations(u[:3])))
            s=set(map(lambda t:triple(*t),permutations(u[3:])))
            h={key(j+8*w)for j in r for w in s}|{key(j+8*w)for j in s for w in r}
            z=min(h);need(k in h and z>=0)
            for p in h:D[p]=z
        R[D[k]]+=v
    return R
def equation(D,label,v):
    t,*L=label.split()
    mask,i,j,x,z,r,s=map(int,L)
    need(mask in range(128)and mask.bit_count()<=2 and 0<=i<=mask and 0<=j<=mask and (i|j)&~mask==0)
    need(all(0<=a<128 for a in (x,z,r,s)) and isinstance(v,int) and t in ('K','A','B'))
    if c[r]!=c[s] or 2 in (c[x],c[z],c[r]):return
    for h in range(128):
        if mask&h:continue
        a=i+h;b=j+h
        if t=='K' and c[x]==c[a] and c[b]==c[z]:
            D[key(triple(x,b,r)+8*triple(a,z,s))]+=3*v
        if c[a]==c[b]!=2 and c[x]==c[z]:
            w=-1 if t=='K' else (c[a]==(1 if t=='A'else 3))-(c[a]==0)
            D[key(triple(b,x,r)+8*triple(a,z,s))]+=v*w
def gram(D,t,indices,weights):
    need(t in [0,1]and indices and weights)
    n=len(indices)
    for q in weights:need(len(q)==n and all(isinstance(a,int) for a in q))
    p=[list(row)for row in zip(*weights)]
    m=[]
    for x,y,z in indices:
        need(all(0<=h<128 and c[h]!=2 for h in (x,y,z)))
        d=Counter([c[x],c[y]]);d[c[z]]+=1-2*t
        m.append(tuple(d[h]for h in (0,1,3)))
    for i,(x,y,z) in enumerate(indices):
        for j in range(i+1):
            if m[i]!=m[j]:continue
            u,v,w=indices[j]
            h=sum(a*b for a,b in zip(p[i],p[j]))
            if h:
                r=(triple(x,y,w)+8*triple(u,v,z) if t else
                   triple(x,y,z)+8*triple(u,v,w))
                # The other triangle is the complex conjugate.
                D[key(r)]+=h*(1 if i==j else 2)
def check(file):
    src=Path(file)
    body=src.read_bytes()
    data=json.loads(gzip.decompress(body)if src.suffix==".gz" else body)
    A=Counter()
    H=data['constant']
    need(isinstance(H,int)and H>0)
    for u in product(S,repeat=3):A[key(9*triple(*u))]+=H
    for k,v in data['rows']:equation(A,k,v)
    print('rows',len(data['rows']),len(A),flush=True)
    for Z in data['tests']:gram(A,*Z)
    print('probes',len(data['tests']),len(A),flush=True)
    W=collapse(A);e=sum(w*w for w in W.values())
    print('orbits',len(W),'squared residual',e,'margin',H*H-27*e,flush=True)
    need(H*H>27*e)
    return W
if __name__=='__main__':
    import sys
    check(sys.argv[1])
