"""Resultant and exact rectangular enclosures at collinear star poles."""
from fractions import Fraction as Q
from math import prod


if not __debug__:
    raise RuntimeError("Assertions are required")

from math import isqrt
class I:
    """Closed enclosure, endpoints stored as multiples of 10^(-140)."""
    D=10**140
    def __init__(self,l,h=None):
        if h is not None:self.l,self.h=l,h
        elif isinstance(l,I):self.l,self.h=l.l,l.h
        else:
            l=Q(l)
            self.l=int(l*self.D//1)
            self.h=-int(-l*self.D//1)
        assert self.l<=self.h
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,b):
        b=I(b)
        return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=I(b)
        v=[x*y for x in(self.l,self.h)for y in(b.l,b.h)]
        return I(min(v)//self.D,-(-max(v)//self.D))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        return prod([self]*n,start=I(1))
    def __truediv__(self,b):
        b=I(b)
        assert b.l*b.h>0
        return self*I(self.D**2//b.h,-(-self.D**2//b.l))
    def sqrt(self):
        assert self.l>0
        return I(isqrt(self.l*self.D),isqrt(self.h*self.D)+1)
    def __repr__(self):return str((self.l/self.D,self.h/self.D))

class C:
    """Rectangular complex enclosure."""
    def __init__(self,r,j=0):
        if isinstance(r,C):self.r,self.j=r.r,r.j
        else:self.r,self.j=I(r),I(j)
    def __neg__(self):return C(-self.r,-self.j)
    def __add__(self,b):
        b=C(b)
        return C(self.r+b.r,self.j+b.j)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=C(b)
        return C(self.r*b.r-self.j*b.j,self.r*b.j+self.j*b.r)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        return prod([self]*n,start=C(1))
    def __truediv__(self,b):
        b=C(b)
        d=b.r**2+b.j**2
        z=self*C(b.r,-b.j)
        return C(z.r/d,z.j/d)
    def __rtruediv__(self,b):return C(b)/self
    def __repr__(self):return str((self.r,self.j))




from math import comb,factorial
from collections import defaultdict
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
    for j,y in enumerate(b):c[i+j]+=x*y
 return c
def times(a,b,*c):
 a=mul(a,b)
 for b in c:a=mul(a,b)
 return a
def add(*args):return [sum(v)for v in zip(*args)]
def neg(x,a):return [x*t for t in a]
def polys(x,y):
 X=[-y,-1];Y=[x+1,-1];Z=[-y,x+y]
 A=add(neg(x*x,mul(Y,Z)),neg(y*y,mul(X,Z)),neg(-1,mul(X,Y)))
 S=add(mul(A,A),neg(-4*x*x*y*y,times(X,Y,Z,Z)))
 # E = x*(1-t**3)*(1-t)**2 - y*(1-(1-t)**3)*t**2 + (1-t)**3-t**3
 E=[x+1,-2*x-3,x+3,-x-3*y-2,2*x+3*y,-x-y]
 return E,S
def sample(x,y):
 E,S=polys(x,y)
 def res(a,b):
    # Pseudoremainder: the initial power of the leading coefficient
    # is m-n+1, so remove n times this exponent in the resultant.
    while b and b[-1]==0:b=b[:-1]
    if not b:return 0
    if len(b)==1:return b[0]**(len(a)-1)
    m=len(a)-1;n=len(b)-1;t=a[:]
    for i in range(m-n+1):
        q=t[-1]
        t=[t[j]*b[-1]-(q*b[j-(len(t)-1-n)] if j>=len(t)-1-n else 0)for j in range(len(t)-1)]
    while t and t[-1]==0:t.pop()
    if not t:return 0
    s=m-len(t)+1-n*(m-n+1)
    a0=res(b,t)*(-1)**(m*n)
    if s>=0:return a0*b[-1]**s
    q,r=divmod(a0,b[-1]**(-s))
    assert r==0
    return q
 return res(E,S)
def line(v):
 top=[]
 for i in range(len(v)):
    k,r=divmod(v[0],factorial(i))
    assert not r
    top.append(k)
    v=[b-a for a,b in zip(v,v[1:])]
 a=[top.pop()]
 while top:
    u=len(top)-1
    a=[-u*a[0]+top.pop()]+[a[i-1]-u*a[i]for i in range(1,len(a))]+[a[-1]]
 return a
def poly():
 # x and y strictly positive on integer grid, then shift back
 grid=[line([sample(x+1,y+1)for x in range(45)])for y in range(45)]
 grid=[line(list(r))for r in zip(*grid)]
 def shift(v):
    return [sum(a*comb(i,j)*(-1)**(i-j)for i,a in enumerate(v)if i>=j)for j in range(len(v))]
 g=[shift(list(r))for r in zip(*(shift(v)for v in grid))]
 c={(i,j):p for i,row in enumerate(g)for j,p in enumerate(row) if p}
 assert max(i+j for i,j in c)==44
 for i,j in c:
    assert i+j<=44 and c.get((j,i))==c[i,j]
 assert sum(a*86**i*59**j for (i,j),a in c.items())==sample(86,59)
 return c

def order(grid,mode):
 c=defaultdict(int)
 for (i,j),v in grid.items():
    k=44-i-j
    a,b,t=[(i,j,k),(i,k,j),(k,i,j)][mode]
    for m in range(a+1):
        for n in range(a-m+b+1):
            c[m,n]+=v*comb(a,m)*comb(a-m+b,n)
 return [[c[i,j]for j in range(45)]for i in range(45)]
def trans(a):
 v=list(a)
 for j in range(len(a)-1):
    for i in range(len(a)-1,j,-1):v[i-1]+=v[i]
 return v
def splitrow(s):
 u=trans(s[::-1])[::-1];v=trans(s)
 return [x<<(len(s)-1-i)for i,x in enumerate(u)],[x<<i for i,x in enumerate(v)]
def rev(a):return list(zip(*a))
def branch(a,depth=0):
 if min(map(min,a))>=0 and a[0][0]>0:return []
 if depth>=50:return ['']
 b,c=map(list,zip(*(splitrow(s)for s in a)))
 return ['L'+s for s in branch(rev(b),depth+1)]+['R'+s for s in branch(rev(c),depth+1)]

def bracket(b):
    u=I(int(b,2)*I.D//(1<<len(b)),1+(1+int(b,2))*I.D//(1<<len(b)))
    return u/(1-u)

def branchbox(path):
    bit=path.replace('L','0').replace('R','1')
    v,u=bracket(bit[::2]),bracket(bit[1::2])
    x=(1+v)/(1+v+u)
    y=I(1)/(1+v+u)
    E,S=polys(x,y)
    while len(S)>3:
        c=E[:]
        while len(c)>=len(S):
            q=c[-1]/S[-1]
            for i,n in enumerate(reversed(S)):c[-1-i]-=n*q
            c.pop()
        E,S=S,c
    re=-S[1]/(2*S[2])
    z=C(re,(S[0]/S[2]-re*re).sqrt())
    X,Y=C(x),C(y)
    U=X*Y+X/z+Y/(1-z)
    L=X+Y+1/z**2+1/(1-z)**2
    J=U**3/L
    print("box",x,y,'root',z,'J',J,flush=True)
    assert J.r.h*2 < -I.D and J.j.l>I.D
    assert re.l>I.D and z.j.l>0

if __name__=='__main__':
    g=poly()
    for m in range(3):
        cases=branch(order(g,m))
        print('chamber',m,'remaining',cases,flush=True)
        if m<2:
            assert not cases
        else:
            assert cases==['LLLLLLRLRLLRLRLLLLLLRRLLRLLRRLLRRLRLLRRRLRRLRLLRLR']
            branchbox(cases[0])
    print('PASS collinear limit with nonreal shape excluded')
