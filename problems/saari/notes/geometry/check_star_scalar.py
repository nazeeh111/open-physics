"""Exact polynomial proof at the j=1/2 scalar-force resonance."""
from fractions import Fraction as Q
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Assertions are required")

class P:
    # Q[u,x,i sqrt(3)] with 0<=u<=9/1000, |x|<=1.
    def __init__(self,a=0):
        self.d=a if isinstance(a,dict) else (a.d if isinstance(a,P)else ({(0,0,0):Q(a)} if a else {}))
    def __add__(self,b):
        o=self.d.copy()
        for k,v in P(b).d.items():
            o[k]=o.get(k,0)+v
            if not o[k]:del o[k]
        return P(o)
    __radd__=__add__
    def __sub__(self,b):return self+-P(b)
    def __neg__(self):return P({k:-v for k,v in self.d.items()})
    def __rsub__(self,b):return P(b)+-self
    def __mul__(self,b):
        out=defaultdict(int)
        for (u,x,i),p in self.d.items():
            for (v,y,j),q in P(b).d.items():
                out[u+v,x+y,(i+j)%2]+=(-3 if i+j>=2 else 1)*p*q
        return P({k:v for k,v in out.items() if v})
    __rmul__=__mul__
    def __pow__(self,n):
        assert n==2
        return self*self
    def __truediv__(self,b):return self*(Q(1)/b)
    def conjugate(self):
        return P({(u,x,i):(-v if i else v)for (u,x,i),v in self.d.items()})
    def base(self,i):return self.d.get((0,0,i),0)
    def part(self,i):
        return sum((abs(v)*Q(9,1000)**j for (j,h,k),v in self.d.items() if k==i and (j or h)),Q(0))
    def bound(self):
        return (abs(self.base(0))+self.part(0))**2+3*(abs(self.base(1))+self.part(1))**2
    def lower(self):
        return max(0,abs(self.base(0))-self.part(0))**2+3*max(0,abs(self.base(1))-self.part(1))**2
    def strip_u(self):
        assert all(k>0 for k,j,i in self.d)
        return P({(k-1,j,i):b for (k,j,i),b in self.d.items()})
    def shift(self):
        from math import comb
        out=defaultdict(int)
        for (k,j,i),v in self.d.items():
            for n in range(k+1):
                out[n,j,i]+=v*comb(k,n)*Q(5,576)**(k-n)*Q(1,81)**n
        return P({j:v for j,v in out.items()if v})
    def report(self,name):
        print(name,'terms',len(self.d),'base',self.base(0),self.base(1),'tail',float(self.part(0)),float(self.part(1)),'lower',float(self.lower())**.5,'upper',float(self.bound())**.5,flush=True)

u=P({(1,0,0):Q(1)})
x=P({(0,1,0):Q(1)})
w=P({(0,0,1):Q(1)})
f,g=(1+x)/2,(1-x)/2
m=[1-u,u*f,u*g]
mu=u*f*g
def edges(v):return [v[0],v[1],v[1]-v[0]]
def center(v):
    c=-m[1]*v[0]-m[2]*v[1]
    return [c,v[0]+c,v[1]+c]
def conj(v):return [p.conjugate()for p in v]
def lap(t):
    return [[(1-m[2])*t[0]+m[2]*t[2],m[2]*(t[1]-t[2])],
            [m[1]*(t[0]-t[2]),(1-m[1])*t[1]+m[1]*t[2]]]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mv(L,a):return [dot(r,a)for r in L]
def mm(L,T):return [[dot(r,c)for c in zip(*T)]for r in L]
a=edges([P(1),(1+w)/2])
b=conj(a)
p=center(a)
q=conj(p)
z=[e**2 for e in a]
t=conj(z)
L,R=lap(z),lap(t)
# Remove g and f respectively from the two edge entries.
l,r=-q[2],q[1]
h=Q(-8,11)
l1=h*(R[0][0]*l+m[1]*(t[1]-t[2])*r)
r1=h*(m[2]*(t[0]-t[2])*l+R[1][1]*r)
A=edges([g*l,f*r])
B=edges([g*l1,f*r1])
for v,y in zip(B,mv(R,A)):assert not (v-h*y).d
D=[x*v+y*t0 for x,y,t0,v in zip(A,B,a,b)]
# Weights m_i*m_j*D_ij/mu with the cancellations made first.
Dw=[m[0]*(l*b[0]+l1*a[0]),m[0]*(r*b[1]+r1*a[1]),u*D[2]]
tau=-dot(Dw,D)/8
tau=tau.shift()
assert tau.bound()<Q(8,1000)**2
tau.report("tau")
phi=[Q(15,8)*d*d-Q(3,2)*x*y for x,y,d in zip(A,B,D)]
def rhs(a0,A0):
    X,Y,Z=[4*y*t0-6*x*d for x,y,t0,d in zip(A0,a0,phi,D)]
    return [(1-m[2])*X+m[2]*(Y-Z),(1-m[1])*Y+m[1]*(X+Z)]
N=[[33*(i==j)-36*v for j,v in enumerate(row)]for i,row in enumerate(mm(L,R))]
adj=[[N[1][1],-N[0][1]],[-N[1][0],N[0][0]]]
def trace(F,G):
    U=edges([v*Q(16,99)for v in mv(adj,[11*x-6*y for x,y in zip(F,mv(L,G))])])
    V=edges([(y-6*x)/11 for y,x in zip(G,mv(R,U))])
    return Q(3,4)*dot(Dw,[r*s+t*w for r,s,t,w in zip(U,b,a,V)])
H=trace(rhs(a,A),rhs(b,B))+dot(Dw,[Q(3,4)*i*j-Q(5,16)*z*z for i,j,z in zip(A,B,D)])
H=H.shift()
assert H.lower()>Q(43,1000)**2 and H.bound()<Q(45,1000)**2
H.report("H")
Chi=[trace([0,0],s)for s in ([-1,-1],[1,0],[0,1])]
Z=[(4*mu*c-Q(17,18)*mass*amp).strip_u()for c,mass,amp in zip(Chi,m,center(A))]
Z=[v.shift()for v in Z]
assert all(v.bound()<Q(52,1000)**2 for v in Z)
for j,s in enumerate(Z):s.report("Z"+str(j))

# Verify ancillary interval bounds used in the last comparison.
upper=Q(9,1000)
assert upper*(1-upper)>Q(5,576)
assert upper**2*81<upper
assert upper/(1-upper)<Q(1,100)
assert (1-upper-Q(1,10)*upper)*Q(43,1000) > 3*2*Q(8,1000)*Q(52,1000)
# Check the determinant formula for L R before specializing eta.
eta=m[0]*u+m[1]*m[2]
for M in [mm(L,R),mm(R,L)]:
    assert not (M[0][0]+M[1][1]-2+3*eta).d
    assert not (M[0][0]*M[1][1]-M[1][0]*M[0][1]-1+3*eta).d
assert not (N[0][0]*N[1][1]-N[1][0]*N[0][1]-(-3)*(-3+108*eta)).d
assert -3*(-3+108*Q(5,576))==Q(99,16)
for i,(v,b0,d0) in enumerate(zip(Dw,(m[0]*m[1],m[0]*m[2],m[1]*m[2]),D)):
    assert not (v*mu-b0*d0).d
print("PASS nonvanishing third coefficient for every positive mass at the half-frequency")
