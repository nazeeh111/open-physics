from decimal import Decimal as Z, getcontext
from math import isqrt
from fractions import Fraction
from itertools import combinations
import sys,time
getcontext().prec=100
class D:
    __slots__=('v','g')
    def __init__(self,v,g):
        self.v=v;self.g=g
    def __add__(u,v):
        if isinstance(v,D):return D(u.v+v.v,[a+b for a,b in zip(u.g,v.g)])
        return D(u.v+v,u.g)
    __radd__=__add__
    def __neg__(u): return D(-u.v,[-a for a in u.g])
    def __sub__(u,v):return u+-v
    def __rsub__(u,v):return -u+v
    def __mul__(u,v):
        if isinstance(v,D):return D(u.v*v.v,[u.v*b+v.v*a for a,b in zip(u.g,v.g)])
        return D(u.v*v,[a*v for a in u.g])
    __rmul__=__mul__
    def __truediv__(u,v):
        if isinstance(v,D):
            q=u.v/v.v
            return D(q,[(a-q*b)/v.v for a,b in zip(u.g,v.g)])
        return D(u.v/v,[a/v for a in u.g])
    def __rtruediv__(u,v):
        q=v/u.v
        return D(q,[-q*a/u.v for a in u.g])
    def sqrt(u):
        t=u.v.sqrt()
        return D(t,[a/(2*t) for a in u.g])

def initial(t):
    a,b,c,p,q,x,y,z,w=t
    zero=a*0;one=zero+1
    m=[one,one,p,q]
    Q=[(zero,zero,one),(zero,zero,-one),(a,zero,zero),(b,c,zero)]
    V=[(x,y,zero),(-x,-y,zero),(zero,zero,z),(zero,zero,w)]
    return m,Q,V

def sqnorm(x):
    return sum(a*a for a in x)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))
def kinetic(m,V):
    return (sum(u*sqnorm(v) for u,v in zip(m,V))-
            sqnorm([sum(u*v for u,v in zip(m,col)) for col in zip(*V)])/sum(m))
pairs=list(combinations(range(4), 2))
def expand(m,Q,V,K):
    q=[Q,V]
    U=[]
    data={(i,j):([],[],[]) for i,j in pairs}
    for n in range(K+1):
        acc=[[0,0,0] for _ in m]
        u=0
        for i,j in pairs:
            d,S,b=data[i,j]
            d.append(diff(q[n][i],q[n][j]))
            s=2*sum(dot(d[k],d[n-k]) for k in range((n+1)//2))
            if n%2==0:s+=sqnorm(d[n//2])
            S.append(s)
            if n==0:
                r=1/s.sqrt()
                b.append(r/s)
            else:
                w=[S[k]*b[n-k] for k in range(1,n+1)]
                r=-sum(k*a for k,a in enumerate(w,1))/(2*n)
                b.append((r-sum(w))/S[0])
            u+=m[i]*m[j]*r
            for k in range(3):
                force=sum(d[l][k]*b[n-l] for l in range(n+1))
                acc[i][k]-=m[j]*force
                acc[j][k]+=m[i]*force
        U.append(u)
        q.append([tuple(x/((n+1)*(n+2)) for x in a) for a in acc])
    return q,U

def evaluate(t,K=16):
    m,Q,V=initial(t)
    q,U=expand(m,Q,V,K)
    return [kinetic(m,V)-U[0]]+U[2::2]

def dual(t):
    return [D(a,[a*0+int(i==j) for j in range(len(t))]) for i,a in enumerate(t)]
def invert(A):
    n=len(A)
    a=[list(row)+[int(i==j)for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=max(range(j,n),key=lambda i:abs(a[i][j]))
        a[i],a[j]=a[j],a[i]
        z=a[j][j]
        a[j]=[u/z for u in a[j]]
        for i in range(n):
            if i!=j:
                z=a[i][j]
                a[i]=[u-z*v for u,v in zip(a[i],a[j])]
    return [row[n:] for row in a]

def refine(t):
    for i in range(10):
        d=evaluate(dual(t))
        mat=invert([a.g for a in d])
        cor=[dot(row,[a.v for a in d]) for row in mat]
        t=diff(t,cor)
        err=max(map(abs,cor))
        print(i,float(err),float(max(sum(map(abs,r))for r in mat)),flush=True)
        if err<Z('1e-84'):break
    d=evaluate(t,24)
    print('coeffs',[float(2*a/((2*k+1)*(2*k+2))) for k,a in enumerate(d)])
    for a in t: print(a)
    m,Q,V=initial(t)
    print('M',sum(m),'I',kinetic(m,Q))

if __name__=='__main__':
    text=open(sys.argv[1]).readlines()[int(sys.argv[2])]
    t=list(map(Z,text.split()[4:]))
    print(t)
    refine(t)
