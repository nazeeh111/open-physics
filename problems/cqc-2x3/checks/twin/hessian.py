"""Rational verification of the two mixed entropy Hessian estimates."""
from math import comb,lcm
from fractions import Fraction as F
from collections import defaultdict

class Poly(dict):
    def __init__(self,a=0):
        if isinstance(a,dict):
            super().__init__({k:v for k,v in a.items() if v})
        elif a:
            super().__init__({(0,0):F(a)})
        else:
            super().__init__()
    def __add__(self,b):
        v=defaultdict(F,self)
        for k,t in Poly(b).items():v[k]+=t
        return Poly(v)
    __radd__=__add__
    def __mul__(self,b):
        d=defaultdict(F)
        for (i,j),a in self.items():
            for (k,l),r in Poly(b).items():d[i+k,j+l]+=a*r
        return Poly(d)
    __rmul__=__mul__
    def __neg__(self):return (-1)*self
    def __sub__(self,b):return self + (-b)
    def __rsub__(self,b):return b+(-self)
    def __pow__(self,n):
        if n==0:return Poly(1)
        if n==1:return self
        v=self**(n//2)
        return v*v*(self if n%2 else 1)


def hess(c,N):
    u=Poly({(1,0):F(1)})
    d=Poly({(0,1):F(1)})
    a=u*d
    e=1-a
    b=1-d
    r=a+b
    U=d*(1-u)
    if c==1:
        K=0;v=0
        for i in range(1,N+1):
            v=v*b+r**(i-1)
            K=K+v*F(1,2*i+3)
        k=F(12,25)
        return k*d*d-1+K*(k*U*e*d*d+d*d+e*(1+d))
    L=sum((r**i-c*b**i)*F(1,2*i+3) for i in range(N))
    k=F(5,1000)+F(202,1000)*a
    t=1-c*(1-u)
    return k*d*(u+L*(1-u)*e) + u*(t*(c*e-1)+L*(u*d*d+e*(1+d)*t))

def net(P):
    m=max(i for i,j in P)
    n=max(j for i,j in P)
    # Bernstein coefficients multiplied by one common positive integer
    den=lcm(*(a.denominator*comb(m,i)*comb(n,j) for (i,j),a in P.items()))
    out=[[0]*(n+1) for _ in range(m+1)]
    for (i,j),v in P.items():
        w=v.numerator*(den//(v.denominator*comb(m,i)*comb(n,j)))
        for a in range(i,m+1):
            for b in range(j,n+1):out[a][b]+=w*comb(a,i)*comb(b,j)
    return out,den

def halve(v):
    n=len(v)-1
    r=v[:]
    l=[r[0]<<n];h=[r[-1]<<n]
    for j in range(n):
        r=[a+b for a,b in zip(r,r[1:])]
        l.append(r[0]<<(n-j-1));h.append(r[-1]<<(n-j-1))
    return l,h[::-1]

def verify(G,depth=0):
    m=min(min(v) for v in G)
    if m>=0:
        return 1,depth,sum(len(v) for v in G),sum(v.count(0) for v in G)
    if depth>28:raise ValueError('range',m)
    a,b=zip(*(halve(v) for v in G))
    l=verify(list(zip(*a)),depth+1)
    r=verify(list(zip(*b)),depth+1)
    return l[0]+r[0],max(l[1],r[1]),l[2]+r[2],l[3]+r[3]

if __name__=='__main__':
    for c,N in [(F(1),8),(F(79,100),21)]:
        p=hess(c,N)
        b,den=net(p)
        print('Hessian',c,N,'bidegree',len(b)-1,len(b[0])-1,'leaves, depth, entries, zeros',verify(b),flush=True)
