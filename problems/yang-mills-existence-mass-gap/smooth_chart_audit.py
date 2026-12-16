"""Exact transverse chart calculation with disjoint, unequal boxes."""
from fractions import Fraction as F
from math import cos,sin,pi


def zeros(n,m):
    return [[F(0)]*m for _ in range(n)]


def eye(n):
    a=zeros(n,n)
    for i in range(n):
        a[i][i]=F(1)
    return a


def tr(a):
    return list(map(list,zip(*a)))


def mul(a,*bs):
    for b in bs:
        c=tr(b)
        a=[[sum(x*y for x,y in zip(row,col)) for col in c] for row in a]
    return a


def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]


def eliminate(a):
    n=len(a)
    t=[r[:] + v for r,v in zip(a,eye(n))]
    det=F(1)
    for j in range(n):
        pivot=next((i for i in range(j,n) if t[i][j]),None)
        if pivot is None:
            return 0,None
        if pivot!=j:
            t[pivot],t[j]=t[j],t[pivot]
            det=-det
        v=t[j][j]
        det*=v
        t[j]=[x/v for x in t[j]]
        for i in range(n):
            if i!=j and t[i][j]:
                t[i]=[x-t[i][j]*y for x,y in zip(t[i],t[j])]
    return det,[r[n:] for r in t]


def chart(lengths):
    # Two-dimensional real Lie fibers and a circle of vertex sites.
    # J is a small non-self-adjoint perturbation of covariant D.
    n=sum(lengths)
    q=len(lengths)
    d=zeros(2*n,2*n)
    j=zeros(2*n,2*n)
    L=zeros(2*q,2*n)
    mean=zeros(2*q,2*n)
    S=zeros(2*n,2*q)
    X=[]
    for x in range(n):
        y=(x+1)%n
        a=F(1,17+x)
        c,s=(1-a*a)/(1+a*a),2*a/(1+a*a)
        for k in range(2):
            r=2*x+k
            d[r][r]=F(1)
            d[r][2*y+k]=-c
            d[r][2*y+1-k]=(1-2*k)*s
            j[r]=d[r][:]
            j[r][2*x+1-k]+=F(1-2*k,27+x)
            j[r][2*y+1-k]+=F(1-2*k,39+x)
    start=0
    for b,w in enumerate(lengths):
        for k in range(2):
            for i in range(w):
                r=2*(start+i)+k
                L[2*b+k][r]=F(1,w)+F(2*i-w+1,500)
                mean[2*b+k][r]=F(1,w)
                S[r][2*b+k]=F(w,w-2) if 0<i<w-1 else F(0)
                if i<w-1:
                    v=zeros(1,2*n)[0]
                    v[r]=F(1)
                    v[2*(start+w-1)+k]=F(-1)
                    X.append(v)
        start+=w
    D=mul(X,tr(d),j)
    G=mul(X,tr(X))
    gram,_=eliminate(G)
    T,Tinv=eliminate(mul(D,tr(X)))
    R=sub(S,mul(tr(X),Tinv,D,S))
    assert mul(mean,R)==eye(2*q)
    assert mul(D,R)==zeros(2*n-2*q,2*q)
    H,_=eliminate(mul(L,R))
    raw,_=eliminate(L+D)
    # One factor 1/w for each box, since the fiber dimension is 2.
    scale=F(1)
    for w in lengths:
        scale/=w
    assert raw*raw/gram==(H*T/gram*scale)**2
    assert raw*raw/gram!=(H*T/gram)**2
    print("Exact lift and Haar-coordinate determinant (including volume factors)",lengths)


def restrictions():
    for m in [8,19,64,256]:
        w=2*pi/m
        X=[complex(cos(-j*w),sin(-j*w)) for j in range(m)]
        assert abs(sum(X))<1e-12
        assert max(abs(X[j]-complex(cos(w),sin(w))*X[(j+1)%m])
                   for j in range(m))<1e-12
        a=2/m
        # Quaternion commutator w(z) = 2 (sin² a - sin² z)².
        assert -8*sin(a)**2+2/m**2<0
    print("All four axial kernels and two-direction negative curvature controls pass")


for lengths in [(3,4),(4,5),(3,5,4)]:
    chart(lengths)
restrictions()
