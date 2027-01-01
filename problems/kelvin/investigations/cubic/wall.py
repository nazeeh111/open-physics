"""Polynomial test for the local tensor calibration. No external libraries."""
from itertools import product,permutations
from math import comb, factorial
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
from collections import defaultdict

class Poly(dict):
    def __init__(self,x):
        if isinstance(x,int): x={(0,0):x}
        super().__init__((k,v) for k,v in x.items() if v)
    def __add__(self,y):
        z=defaultdict(int,self)
        for k,c in Poly(y).items(): z[k]+=c
        return Poly(z)
    __radd__=__add__
    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):
        z=defaultdict(int)
        for (a,b),c in self.items():
            for (e,f),t in Poly(y).items():z[a+e,b+f]+=c*t
        return Poly(z)
    __rmul__=__mul__
    def __pow__(self,n):
        p=Poly(1)
        for i in range(n): p=p*self
        return p

def build(idx):
    t=defaultdict(int)
    for k in permutations(idx):t[k]=1
    for i in range(3):
        for k in permutations((i,2,2)):
            t[k]=-t[i,0,0]-t[i,1,1]
    assert all(sum(t[i,j,j] for j in range(3))==0 for i in range(3))
    return t

def gram(a,b):
    return sum(a[i]*b[i] for i in product(range(3),repeat=3))
def flux(a,b,i,j):
    return sum(a[i,k,l]*b[j,k,l] for k,l in product(range(3),repeat=2))
x=Poly({(1,0):1})
y=Poly({(0,1):1})
def term(a):
    return x*(y*y*a[2,0,0]-a[2,2,2])+(1-x*x)*y*a[2,2,0]
def elem(a,b,c=7,d=5):
    z=(2*d*(1-x*x)*flux(a,b,2,2)+2*d*x*y*(flux(a,b,2,0)+flux(a,b,0,2))+c*x*x*gram(a,b))
    return z*(1+x*x)**2-4*d*term(a)*term(b)

def minor(M,n):
    D=Poly(0)
    for p in permutations(range(n)):
        s=Poly((-1)**sum(i>j and p[i]<p[j] for i,j in product(range(n),repeat=2)))
        for i,j in enumerate(p):
            s=s*M[i][j]
        D+=s
    return D

def table(D,m):
    """Coefficients after y^2=r/(1+r), multiplying by (1+r)^m."""
    assert all(a%2==b%2==0 and b<=2*m for a,b in D)
    T=defaultdict(int)
    for (a,b),v in D.items():
        for i in range(m-b//2+1):
            T[a//2,b//2+i]+=v*comb(m-b//2,i)
    return T


def radical_product(A,B):
    """(a+b sqrt(10)) times (c+d sqrt(10))."""
    a,b=A
    c,d=B
    return a*c+10*b*d,a*d+b*c


def weights(n):
    """Lagrange values of degree n at the sharp root, scaled by 45^n n!."""
    W=[]
    for i in range(n+1):
        a=(comb(n,i)*(-1)**(n-i),0)
        for j in range(n+1):
            if i!=j:
                a=radical_product(a,(50-45*j,4))
        W.append(a)
    assert sum(a for a,b in W)==45**n*factorial(n)
    assert sum(b for a,b in W)==0
    return W


def positive(a,b):
    if b==0:return a>0
    if b>0:return a>=0 or a*a<10*b*b
    return a>0 and a*a>10*b*b


def run():
    # The two blocks have respectively even and odd parity in index 1.
    even=((0,0,0),(0,1,1),(0,0,2),(1,1,2))
    odd=((0,0,1),(1,1,1),(0,1,2))
    A=list(map(build,even+odd))
    assert all(not elem(i,j) for i in A[:4] for j in A[4:])
    for name,V in [('even',A[:4]),('odd',A[4:])]:
        matrices=[[[elem(i,j,c,1) for j in V] for i in V]
                  for c in range(len(V)+1)]
        for n in range(1,len(V)+1):
            W=weights(n)
            ds=[minor(K,n) for K in matrices[:n+1]]
            m=max(b for D in ds for a,b in D)//2
            T=[table(D,m) for D in ds]
            coeff=[]
            for i in range(3*n+1):
                for j in range(m+1):
                    a=sum(T[k][i,j]*W[k][0] for k in range(n+1))
                    b=sum(T[k][i,j]*W[k][1] for k in range(n+1))
                    if (a,b)==(0,0):continue
                    assert positive(a,b),(name,n,i,j,a,b)
                    coeff.append((i,j))
            assert any(j==0 for i,j in coeff)
            assert any(j==m for i,j in coeff)
            if name=='even' and n==4:
                # Highest r power, i.e. y=1. The first surviving power
                # of x^2 for a general c is 2 and gives the obstruction.
                assert all(t[i,m]==0 for t in T for i in range(2))
                assert all(t[2,m]==180*c*c-400*c+208 for c,t in enumerate(T))
                assert (2,m) not in coeff
            print(name,n,'second degree',m,'positive coefficients',len(coeff),
                  'first powers at y=0,1',*[min(i for i,j in coeff if j==k) for k in (0,m)])
    print('Sharp constant (50 + 4 sqrt(10))/45.  Rational comparison 7/5.')
    assert (63-50)**2>16*10

if __name__=='__main__':
    run()

