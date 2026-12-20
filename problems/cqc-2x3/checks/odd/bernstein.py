"""Rational Bernstein coefficients on closed boxes for the small-mean bound."""
from math import comb,lcm
from itertools import product
from fractions import Fraction as F
from functools import cache
import json
def f(u):return u if isinstance(u,F) else F(str(u))
def ck(cond,msg='check'):
    if not cond:raise ValueError(msg)
def clean(x):return {k:v for k,v in x.items() if v}
class P:
    def __init__(self,n,d):
        self.n=n
        self.d=clean(d if isinstance(d,dict) else {(0,)*n:f(d)})
    def coerce(self,y):
        if isinstance(y,P):
            ck(self.n==y.n);return y
        return P(self.n,y)
    def __add__(self,y):
        z=self.d.copy()
        for k,v in self.coerce(y).d.items():z[k]=z.get(k,0)+v
        return P(self.n,z)
    __radd__=__add__
    def __neg__(self):return P(self.n,{k:-v for k,v in self.d.items()})
    def __sub__(self,y):return self+(-self.coerce(y))
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        z={}
        for i,u in self.d.items():
            for j,v in self.coerce(y).d.items():
                k=tuple(a+b for a,b in zip(i,j))
                z[k]=z.get(k,0)+u*v
        return P(self.n,z)
    __rmul__=__mul__
    def __truediv__(self,y):return self*(1/f(y))
    def __pow__(self,k):
        ck(k>=0)
        if k==0:return P(self.n,1)
        if k==1:return self
        u=self**(k//2);v=u*u
        return v if k%2==0 else self*v
    def degree(self):
        return tuple(max((i[j]for i in self.d),default=0)for j in range(self.n))
    def at(self,*x):
        return sum(c*mult(tuple(j**i for i,j in zip(k,x)))for k,c in self.d.items())
def var(n,i):return P(n,{tuple(int(j==i)for j in range(n)):F(1)})
def mult(x):
    y=1
    for t in x:y*=t
    return y

@cache
def matrix(n,lo,hi):
    # Bernstein values of the powers at an interval, cleared jointly
    ck(lo<hi)
    d=lcm(lo.denominator,hi.denominator)
    a=int(lo*d);b=int(hi*d)
    den=lcm(*(comb(n,k)for k in range(n+1)))
    mat=[]
    for k in range(n+1):
        column=[]
        for i in range(n+1):
            # probability for j copies of the upper endpoint in k draws
            z=sum(comb(i,j)*comb(n-i,k-j)*a**(k-j)*b**j for j in range(k+1))
            column.append(z*d**(n-k)*(den//comb(n,k)))
        mat.append(column)
    return den*d**n,mat
def bern(p,box,deg=None):
    deg=p.degree() if deg is None else deg
    D=lcm(*(v.denominator for v in p.d.values()))
    u={k:int(D*v)for k,v in p.d.items()}
    for a in sorted(range(p.n),key=lambda j:deg[j]):
        lo,hi=box[a]
        den,M=matrix(deg[a],f(lo),f(hi))
        D*=den
        out={}
        for k,v in u.items():
            for i,t in enumerate(M[k[a]]):
                if t:
                    l=(*k[:a],i,*k[a+1:])
                    out[l]=out.get(l,0)+v*t
        u=clean(out)
    return u,D
def floorpoly(p,box):
    b,d=bern(p,box)
    return F(min(b.values()),d)if len(b)==mult([k+1 for k in p.degree()])else min(F(min(b.values(),default=0),d),F(0))

c=F(79,100)
N=12
def coeff(i,j):return F(comb(i+j,i),(i+j)*(2*i+2*j-1))*(1-c if i==1 else 1)
def series(i0=1):
    for n in range(2,N+1):
        for i in range(i0,n):
            yield i,n-i,coeff(i,n-i)
def scalar(x,z,v,op):
    a,b=(z,x)if op else (x,z)
    s=a*a;t=b*b
    g=sum((2-i)*y*s**(i-1)*t**(j-1)for i,j,y in series())
    h=sum((i-1)*y*s**(i-2)*t**(j-1)for i,j,y in series(2))
    k=sum((j if i==1 else 2-i)*y*s**(i-1)*t**(j-1)for i,j,y in series())
    l=sum((i+j-2)*y*s**(i-2)*t**(j-1)for i,j,y in series(2))
    for w in [g,h,k,l]:
        ck(P(3,{I:abs(t)for I,t in w.d.items()}).at(F(1,4),F(1,4),1)<=F(1,2))
    r=f(.072)if op else f(.062)
    L=g+h*(v*v+2*a*v+3*a*a)
    if op:
        D=z*z
        T=(f(.0825)+f(.47)*z*z)*D+f(.0079)*(v-z)*z-f(.0008)*(v-z)**2
    else:D=P(3,1);T=f(.069)+f(.308)*s
    den=k+l*v*v
    numer=k+l*(v*v+v*a+s)-r
    # Uniform error in the unscaled determinant less than 40/10^8
    return (D*L-T)*den-D*numer*numer-f(.0000004)*D

def scalars():
    tail=F(16**3,8**(N+1))*F(8,7)
    ck(tail<F(1,10**8))
    for op in [False,True]:
        q=scalar(*(var(3,i)for i in range(3)),op)
        print('degree',op,q.degree(),len(q.d),flush=True)
        def walk(a,b,n):
            L=floorpoly(q,[(0,.25),(.2,.25),(a,b)])
            if L>0:return [L]
            ck(n<12,(a,b,L))
            return walk(a,(a+b)/2,n+1)+walk((a+b)/2,b,n+1)
        vals=walk(F(-1),F(1),0)
        print('scalar',op,len(vals),float(min(vals)),flush=True)
