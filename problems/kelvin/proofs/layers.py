"""Rational Voronoi cells for a bi-infinite binary sequence of staggered site layers."""
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache
from collections import Counter,defaultdict
import math
from math import isqrt
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(k,a):return tuple(k*x for x in a)
def dot(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b):
    x,y,z=a;u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u
def det(a,b,c):return dot(a,cross(b,c))
def points(bits):
    # The layer before the window sets an irrelevant transverse origin.
    X=Y=Z=0
    for i,b in enumerate(bits):
        j=i-3
        if j%2:X+=16*b
        else:Z+=16*b
        if j%2:q=[(X-8,Y,Z),(X+8,Y,Z),(X,Y,Z+16)]
        else:q=[(X,Y,Z-8),(X,Y,Z+8),(X+16,Y,Z)]
        for t,u in zip('abz',q[:3-b]):yield j,t,u
        if i+1<len(bits):
            a=16-2*(b+bits[i+1])
            yield j,'i',(X+16,Y+a//2,Z+16)
            Y+=a
def weight(bits,j,k):
    if k=='i':return -1100*(bits[3+j]+bits[4+j])
    if k=='z':return 254+400*(bits[2+j]+bits[4+j])
    return 240*bits[3+j]
def shell(bits,t):
    # Distances strictly below 30. Missing layer points are at least 30 away in y.
    points0=list(points(bits))
    x=next(w for j,v,w in points0 if not j and v==t)
    h={}
    for j,v,w in points0:
        a,b,c=sub(w,x)
        for s,u in product([(a%32),(a%32)-32],[(c%32),(c%32)-32]):
            r=(s,b,u)
            if 0<dot(r,r)<30**2:
                assert r not in h and -3<=j<=2
                if v=='z':assert j>=-2
                h[r]=(j,v,weight(bits,0,t)-weight(bits,j,v))
    assert all(abs(w)<3300 for j,v,w in h.values())
    return h
def vector(A):
    v=(0,0,0)
    for a,b in zip(A,A[1:]+A[:1]):v=add(v,cross(a,b))
    return mul(F(1,2),v)
@lru_cache(None)
def poly(B):
    # Weighted support plane 200 N.x <= 100 N.N + w_i - w_j.
    R=[a for a,w in B];H=[100*dot(a,a)+w for a,w in B];assert min(H)>0
    # The oriented area vectors below give a spanning, positive zero combination.
    faces=defaultdict(list)
    for i,j,k in combinations(range(len(R)),3):
        a,b,c=R[i],R[j],R[k]
        u=cross(b,c);d=200*dot(a,u)
        if not d:continue
        v,w=cross(c,a),cross(a,b)
        y=tuple(H[i]*x+H[j]*t+H[k]*s for x,t,s in zip(u,v,w))
        if d<0:d=-d;y=mul(-1,y)
        if any(200*dot(q,y)>h*d for q,h in zip(R,H)):continue
        assert sum(200*dot(q,y)==h*d for q,h in zip(R,H))==3
        assert dot(y,y)<196*d*d,(R,y,d)
        for z in (i,j,k):
            faces[z].append(({i,j,k}-{z},tuple(F(t,d) for t in y)))
    # At a vertex, the two other active planes index the two face edges.
    A={};vol=0
    for i,G in faces.items():
        assert len(G) in (5,6),G
        cycle=[G.pop()]
        while G:
            l=next(x for x in G if x[0]&cycle[-1][0])
            cycle.append(l);G.remove(l)
        for j,(l,p) in enumerate(cycle):
            assert len(l&cycle[j-1][0])==1
            assert (l&cycle[j-1][0])!=(l&cycle[(j+1)%len(cycle)][0])
        P=tuple(x[1] for x in cycle);r=R[i];V=vector(P)
        if dot(V,r)<0:P=P[::-1];V=mul(-1,V)
        for j in range(len(P)):assert det(P[j-2],P[j-1],P[j])>0
        t=dot(V,r)/dot(r,r)
        assert t>0 and V==mul(t,r)
        vol+=dot(V,P[0])/3
        A[r]=P,V,t
    assert len(A)>=12
    assert all(sum(V[h] for P,V,t in A.values())==0 for h in range(3))
    assert any(det(a,b,c) for a,b,c in combinations(A,3))
    return vol,A
def shape(bits,t):
    h=shell(bits,t)
    vol,Q=poly(tuple((r,h[r][2]) for r in sorted(h,key=lambda a:(dot(a,a),a))))
    return vol,{r:(h[r][:2],*z) for r,z in Q.items()}

def avg_area(A):
    return sum(float(t)*math.sqrt(dot(r,r)) for r,(_,P,V,t) in A.items())/256
def library():
    rows={}
    for bits in product(range(2),repeat=7):
        Q={}
        for t in ('abiz' if not bits[3] else 'abi'):
            v,A=shape(bits,t)
            n=14+bits[3]+bits[4] if t=='i' else 12 if t=='z' or bits[3] else 14
            assert len(A)==n
            assert sum(len(p[1])==5 for p in A.values())==12
            Q[t]=(v-4096,A)
        assert Q['a'][0]==Q['b'][0]
        rows[bits]=Q
    return rows
def probe():
    data=library()
    for s in ['0000000','0001000','0010000','0000100','0011000','0001100','1111111','0101010','1010101']:
        d=data[tuple(map(int,s))]
        print(s,[(t,round(float(v),3),round(avg_area(A),6)) for t,(v,A) in d.items()],flush=True)
    print('cache',poly.cache_info())
if __name__=='__main__':probe()
