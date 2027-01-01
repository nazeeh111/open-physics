"""Exact sign certificates for the compression curvature at a fractional optimum."""
from collections import defaultdict
from math import comb

class P(dict):
    def __init__(self,x):
        if isinstance(x,int):
            x={(0,0,0):x}
        super().__init__((k,v) for k,v in x.items() if v)
    def __add__(self,x):
        y=defaultdict(int,self)
        for k,v in P(x).items(): y[k]+=v
        return P(y)
    __radd__=__add__
    def __neg__(self):
        return P({k:-v for k,v in self.items()})
    def __sub__(self,x):
        return self+-P(x)
    def __rsub__(self,x):
        return P(x)+-self
    def __mul__(self,x):
        y=defaultdict(int)
        x=P(x)
        for (i,j,k),v in self.items():
            for (l,m,n),w in x.items():
                y[i+l,j+m,k+n]+=v*w
        return P(y)
    __rmul__=__mul__
    def __pow__(self,e):
        if not e:return P(1)
        a=self**(e//2)
        return a*a*(self if e%2 else 1)

def certificates(scale=2,mult=1):
    g=P({(1,0,0):1})
    B=P({(0,1,0):1})
    D=P({(0,0,1):1})
    T=g+D+1
    h=T+B
    R=h*D+B
    A=D+h*B
    C=D**2-B**2+A
    V=h*T-D-1
    G=g*(T+D+1)
    L=h**2*C-G*A
    E=D*V+C
    J=h*R*(D+1)*(D+1+B*T)*C+h*R*T*D*B*G-G**2*B**2*D
    Y=B*(scale*D*R*G-mult*T*L)
    Z=mult*h*C*L
    W=R*V*Y+E*Z
    K=h*R*T*A*Y*(W+E*Z)+J*Z**2
    print("L,W,K",len(L),len(W),len(K))
    if min(L.values())<=0 or min(W.values())<=0:
        raise ValueError("auxiliary sign check failed")
    return K,B,D

def polynomial_check(K,B,D,S):
    n=max(k[0] for k in K)
    lengths=[]
    pol=[P({(0,j,k):v for (i,j,k),v in K.items() if i==a})*S**a for a in range(n+1)]
    for l in range(n+1):
        c=sum(comb(n-i,l-i)*pol[i]*B**(l-i) for i in range(l+1))
        p=max(j for (_,j,k) in c)
        z=defaultdict(int)
        for (_,j,k),v in c.items():
            for m in range(j,p+1):
                z[m,k]+=v*comb(p-j,m-j)*3**(p-j)
        if not z or min(z.values())<=0:
            raise ValueError("curvature sign check failed")
        lengths.append(len(z))
    print("K, counts of strictly positive transformed coefficients",lengths)

if __name__=="__main__":
    K,B,D=certificates()
    polynomial_check(K,B,D,B*(1+D+7*B)+3*D**2)
