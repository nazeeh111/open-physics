"""An exact sharp construction for one immediate split and up to two forced steps."""
from fractions import Fraction as F
from itertools import combinations,product
from math import isqrt
from pathlib import Path
import json
if not __debug__:raise SystemExit('Assertions required')
def polynomial(x):return x**6-78*x**4+8*x**3+57*x*x-8
lo,hi=F(41226,100000),F(41227,100000)
assert polynomial(lo)<0<polynomial(hi)
assert 114*lo-312*hi**3>0
for _ in range(100):
    m=(lo+hi)/2
    if polynomial(m)<0:lo=m
    else:hi=m
def root(q):
    k=1<<110
    t=isqrt((q.numerator*k*k)//q.denominator)
    return F(t,k),F(t+1,k)
basis=list(product(range(6),range(2),range(2)))
intervals={i:(lo**a*root(2*lo)[0]**b*root(F(3))[0]**c,
              hi**a*root(2*hi)[1]**b*root(F(3))[1]**c) for i in basis for a,b,c in [i]}
# Integer polynomial reduction modulo f(x), z^2-2x and h^2-3.
class V:
    def __init__(self,q=0):
        self.v=q if type(q)==dict else ({(0,0,0):q} if q else {})
    def __neg__(self):return V({k:-a for k,a in self.v.items()})
    def __add__(self,w):
        if not isinstance(w,V):w=V(w)
        t=dict(self.v)
        for k,a in w.v.items():
            t[k]=t.get(k,0)+a
            if not t[k]:del t[k]
        return V(t)
    __radd__=__add__
    def __sub__(self,w):return self+(-w)
    def __rsub__(self,w):return -self+w
    def __mul__(self,w):
        if not isinstance(w,V):w=V(w)
        t={}
        def put(i,j,k,n):
            if i>=6:
                for h,c in [(4,78),(3,-8),(2,-57),(0,8)]:put(i+h-6,j,k,c*n)
                return
            key=i,j,k;t[key]=t.get(key,0)+n
            if not t[key]:del t[key]
        for (a,b,c),p in self.v.items():
            for (i,j,k),q in w.v.items():
                put(a+i+b*j,b^j,c^k,p*q*(1+b*j)*(1+2*c*k))
        return V(t)
    __rmul__=__mul__
    def bounds(self):
        return tuple(sum(y*intervals[k][d^(y<0)] for k,y in self.v.items()) for d in range(2))
    def nonzero(self):
        if not self.v:return False
        a,b=self.bounds()
        assert a>0 or b<0
        return True
x,z,h=(V({p:1}) for p in [(1,0,0),(0,1,0),(0,0,1)])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[i-2]*b[i-1]-b[i-2]*a[i-1] for i in range(3))
def nonzero(A):return any(w.nonzero() for w in A)
D=1-3*x*x;A=x*(3-x*x);H=2*x*z
P=(A,D,H);Q=(D,A,H)
one=V(1);zero=V(0)
axes=[(one,zero,zero),(zero,one,zero),(zero,zero,one)]
N=dot(P,P);M=H*H;C=dot(P,Q)
assert D.bounds()[0]>0
assert not (N-9*D*D).nonzero() and not (N-dot(Q,Q)).nonzero()
assert not ((3*M+C)*(3*M+C)*(3*M+C)-27*M*(N-M)*(N-M)).nonzero()
assert (1000*C-788*N).bounds()[0]>0 and (789*N-1000*C).bounds()[0]>0
assert (1000*M-259*N).bounds()[0]>0 and (260*N-1000*M).bounds()[0]>0
seeds=[P,Q]+axes
forced=[]
def append_forced(a,b,r):
    i=len(seeds)
    seeds.extend((r,cross(seeds[a],r),cross(seeds[b],r)))
    forced.append([a,b,i,i+1,i+2])
for i,j in [(2,1),(3,0)]:
    L=seeds[i];U=seeds[j]
    for sign in [1,-1]:
        w=cross(L,U)
        B=tuple(3*D*l+u+sign*h*v for l,u,v in zip(L,U,w))
        append_forced(i,j,B)
append_forced(4,0,(one,-x,z))
append_forced(4,1,(-x,one,z))
n=len(seeds)
assert n==23 and all(nonzero(u) for u in seeds)
E=set()
for i,j in combinations(range(n),2):
    assert nonzero(cross(seeds[i],seeds[j])),(i,j)
    if not dot(seeds[i],seeds[j]).nonzero():E.add((i,j))
T={t for t in combinations(range(n),3) if set(combinations(t,2))<=E}
def edge(a,b):return tuple(sorted((a,b))) in E
assert (2,3,4) in T
for a,b,i,j,k in forced:
    assert (i,j,k) in T and edge(a,j) and edge(b,k)
for a,b in zip(forced[::2],forced[1::2]):
    assert a[0]==b[0] and edge(a[2],b[2])
def colour(chosen,off):
    if any(edge(a,b) for a,b in combinations(chosen,2)):return None
    missing=[t for t in T if set(t).isdisjoint(chosen)]
    if not missing:return sorted(chosen)
    for i in min(missing):
        if i not in off:
            lab=colour(chosen|{i},off)
            if lab is not None:return lab
for i,j in product((0,1),repeat=2):
    on={k for k,v in enumerate((i,j)) if v};off={0,1}-on
    lab=colour(on,off)
    assert (lab is None)==bool(i*j)
    print('seeds',i,j,'marks',lab)
print(n,'rays,',len(E),'edges,',len(T),'bases')
lower=C.bounds()[0]/N.bounds()[1]
upper=C.bounds()[1]/N.bounds()[0]
step=10**16
print('cosine times 10^16 strictly between',lower*step//1-1,'and',upper*step//1+1)
if __name__=='__main__':
    doc={'coefficient_order':basis,'coordinates':[[[w.v.get(k,0) for k in basis] for w in row] for row in seeds],
         'edges':sorted(E),'bases':sorted(T),'forced':forced}
    dst=Path('cert/split.json')
    raw=json.dumps(doc,separators=(',',':'))+'\n'
    if dst.is_file():assert dst.read_text()==raw
    else:
        with dst.open('x') as out:out.write(raw)
    print('Verified',dst)
