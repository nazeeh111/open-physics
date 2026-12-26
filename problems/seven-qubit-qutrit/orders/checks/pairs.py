"""Read and check a sum of nonnegative two-copy expressions.
Pure integer arithmetic. No numerical arrays, solver or prebuilt orbit
matrix is used here. Rows of the physical projector are indexed by
integers from 0 through 127, with marked sites in the low bits.
"""
import json
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
def require(q):
    if not q:raise ValueError('invalid certificate')
def check(d):
    m,b,D=d['m'],tuple(map(int,d['b'])),d['den']
    k=Counter(b)
    mask=(1<<m)-1
    order=d.get('order',3)
    require(order in [3,4] and 1<=m<=7 and len(b)==3)
    require(set(b)<=set(range(order)) and type(D) is int and D>0)
    charge=[((mask&n).bit_count()+(0 if order==3 else 2*(n>>m).bit_count()))%order for n in range(128)]
    @cache
    def atom(a,b,c,d):
        # Product P[a,b] P[c,d]. Independent phase rotations kill a
        # moment unless every site has matching total bit counts.
        u,v=charge[a],charge[c]
        if not k[u]*k[v] or charge[b]!=u or charge[d]!=v:return
        if (a&c,a|c)!=(b&d,b|d):return
        def form(p,q,r,s):
            letter=[1*((p>>j)&1)+2*((q>>j)&1)+4*((r>>j)&1)+8*((s>>j)&1)for j in range(7)]
            un=sorted(min(w,15-w)for w in letter[m:]) if order==3 else sorted(letter[m:])
            return tuple(sorted(letter[:m])+un)
        t=[form(a,b,c,d),form(c,d,a,b),form(b,a,d,c),form(d,c,b,a)]
        if u==v and k[u]==1:
            t+=[form(a,d,c,b),form(c,b,a,d),form(b,c,d,a),form(d,a,b,c)]
        return min(t)
    H=Counter()
    for a,c in product(range(128),repeat=2):H[atom(a,a,c,c)]+=D
    for (S,i,j,x,z,typ),w in d['linear']:
        require(0<=S<128 and S.bit_count()<=2 and 0<=i<=S and 0<=j<=S and i&~S==j&~S==0)
        require(0<=x<128 and 0<=z<128 and isinstance(w,int))
        for t in range(128):
            if S&t:continue
            r=i+t;s=j+t
            tr=atom(s,r,x,z)
            if typ=='K':
                H[atom(x,r,s,z)]+=3*w
                H[tr]-=w
            else:
                require(typ in k)
                H[tr]+=w*(3*(charge[r]==typ)-k[typ])
    for (typ,q),w in d['rays']:
        require(typ in range(4) and w>0 and isinstance(w,int) and q)
        for x,z,h in q:require(0<=x<128 and 0<=z<128 and isinstance(h,int))
        u=charge[q[0][0]]
        if typ==3:require(k[u] and all(charge[x]==charge[z]==u for x,z,h in q))
        for (x,z,h),(y,t,l)in product(q,repeat=2):
            v=w*h*l
            if typ==0:H[atom(x,y,z,t)]+=v
            if typ==1:H[atom(x,y,t,z)]+=v
            if typ==2:H[atom(x,z,t,y)]+=v
            if typ==3:
                H[atom(x,y,t,z)]+=k[u]*v
                H[atom(x,z,t,y)]-=v
    H.pop(None,None)
    if any(H.values()):
        keys=[(t,v)for t,v in H.items()if v]
        raise ValueError((m,b,len(keys),keys[:2]))
    print(m,b,len(H),'classes',len(d['linear']),'equalities',len(d['rays']),'nonnegative forms',flush=True)
if __name__=='__main__':
    import sys
    import gzip
    p=Path(sys.argv[1]); b=p.read_bytes()
    rows=json.loads(gzip.decompress(b)if p.suffix==".gz" else b)
    for x in rows:check(x)
