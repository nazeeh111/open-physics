"""Scalar eliminations and the symmetric polynomials for star-rank-one.md."""
import sympy as s
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

if not __debug__:
    raise RuntimeError("Assertions are required")


def zero(z):
    assert s.cancel(z) == 0


def second_condition():
    a,b,c,r,V,w,T,t=s.symbols("a b c r V w T t")
    A=r*a-c
    J=b-r
    H=A**2+r*J**2
    M=r/H
    d=-A/H
    k=-r*J/H
    B=J*V/12-A/(4*r)
    tau=s.Rational(9,2)*w-(5-3*r)*V/2
    v=-3*(3*r+12+b)/A

    def put(z):
        return s.cancel(z.subs(T,tau).subs(w,B).subs(V,v))

    zero(put(V-12*((r+3)*d-k*w)))
    zero(put((2*r+6)*k+2*r*d*w-s.Rational(1,2)))
    zero(put(T)+3*(3*A**2+3*b*b*r+18*b*r**2+16*b*r+
                         27*r**3+48*r*r-240*r)/(8*r*A))
    z1=-s.Rational(3,4)-9/(4*r)-V*(w/4+T)
    z2=s.Rational(9,4)+9/(4*r)+V*(w/4+3*T/2)
    B2=-3*V*(1-1/r)
    C2=2/r*(z2-27/(2*r)-(r/2-1)*V**2-2*V*w)
    D0=s.Rational(3,2)+a*V/6+b/(2*r)
    D1=-V/6-a/(2*r)
    D2=1/(2*r)
    D=D0+D1*t+D2*t**2
    cubic=t**3-a*t**2+b*t-c
    # The remainder of D is fixed by its three moments.
    rem=s.rem(D*(t**2+r)-2*t**2-2*w*t+6,cubic,t)
    zero(put(rem))
    S=2*(-d*V/6-k/(2*r))+2*M/r*(-w*(r*D1+A*D2)-(r+3)*(D0-r*D2))
    # Direct moment extraction, with the common denominator removed.
    mom=s.rem((-A*t+r*J)*D**2,cubic,t).coeff(t,2)
    zero(put(mom-s.cancel(S*H)))
    eq=d*B2-k*C2-6*M*(z1-z2/r)-15*S/2
    poly=s.Poly(s.cancel(put(s.cancel(eq*H))*8*r**2*A**2/3),a,b,c,r,domain=ZZ)
    # Independent homogeneous second-order equality at an earlier exponent.
    z,k=s.symbols("z k")
    k0=-(z-4)**2/(12*((1+r)*z+4*(1-r)))
    kdyn=z*(-3*k-144*k**2/(z-4)**2)/(2*r)-36*k**2/(z-4)
    kforce=(3-9/(2*r))*k**2
    zero((kdyn-kforce).subs(k,k0)-(z-4)**2*(r*(10*z**2-56*z+64)+
                15*z**2-24*z+48)/(96*r*(r*z-4*r+z+4)**2))
    return poly


# The cubic has roots equal to the normalized signed inner lengths.
R,u,v=ring('u,v',ZZ)
O=R.zero
I=R.one
class T:
    def __init__(self,x):
        self.c=x.c if isinstance(x,T) else x if isinstance(x,tuple) else (I*x,O,O)
    def __add__(self,o):return T(tuple(x+y for x,y in zip(self.c,T(o).c)))
    __radd__=__add__
    def __neg__(self):return T(tuple(-x for x in self.c))
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        a,b,c=self.c;x,y,z=T(o).c
        g=c*z
        f=b*z+c*y+g
        return T((a*x+v*f,a*y+b*x+v*g-u*f,a*z+b*y+c*x-u*g+f))
    __rmul__=__mul__
    def __pow__(self,j):
        if j==0:return T(1)
        if j==1:return self
        x=self**(j//2)
        return x*x*(self if j%2 else 1)
    def tr(self):
        return 3*self.c[0]+self.c[1]+self.c[2]*(1-2*u)
    def adj(self):
        return self*self-self*self.tr()+exact((self.tr())**2-(self*self).tr(),2)
    def norm(self):
        a,b,c=(self*self.adj()).c
        assert not b and not c
        return a
def exact(p,d):
    if isinstance(d,int):
        assert all(c%d==0 for c in p.values())
        return p.quo_ground(d)
    return p.exquo(d)
t=T((O,I,O))
prodOther=t*t-t+u
delta2=(1-t)**2-4*prodOther
der=3*t*t-2*t+u
ell=1-t-u
h_i=t*t*(3*t**3-1+3*u-3*v)-delta2*(1-t)*ell
Disc=u**2-4*u**3-4*v-27*v**2+18*u*v
H=-1+4*u-8*v
h_m=h_i.adj()
h=h_i.norm()
N=(h_i*prodOther**3).tr()
S=(h_i*t**3).tr()
U=(h_m*t*t).tr()
assert 2*U==-H*S
Delt=-der*delta2*ell # D times delta_i
A=exact((Delt*h_m).tr(),Disc) # A / D
B=-(der*ell.adj()*h_i).tr()
C=ell.norm()
E=A-H*C
W=H*N
a=A
b=H*B
c=C*H
r=h
d2=Disc*H
F=3*d2*E**2+3*b**2+18*b*r+16*b*W+27*r**2+48*r*W-240*W**2
def second():
    pol=second_condition()
    out=O
    for (i,j,k,l),m in pol.terms():
        assert (k-i)%2==0
        n=l+(k-i)//2-2
        assert n>=0 and i+j+k+n<=4
        out+=int(m)*a**i*b**j*c**k*d2**((i+k)//2)*r**n*W**(4-i-j-k-n)
    return out
def first():
    L=h_i*(-3*F)+Delt*(8*H*h*E)
    X=L*L*prodOther**9
    return 2*(X*X).tr()-X.tr()**2
def degree(P):return max(2*i+3*j for i,j in P)

def rows(p):
    t=[[0]*(max(i for i,j in p)+1) for _ in range(max(j for i,j in p)+1)]
    for (i,j),c in p.items():t[j][i]=int(c)
    return t


def equations():
    # In the d=0 cases S=0, regular, half-order, earlier fractional.
    X=h_i**2*prodOther**9
    cancel=2*(X**2).tr()-X.tr()**2
    tie=b+3*r+12*W
    p=[16*(b-r)-48*(W-r),-8*(b-r)-12*(W+r),b-r]
    q=[64*r+48*W,-56*r-24*W,10*r+15*W]
    early=(p[0]*q[2]-p[2]*q[0])**2-(p[0]*q[1]-q[0]*p[1])*(p[1]*q[2]-q[1]*p[2])
    half=16*p[0]+4*p[1]+p[2]
    return [(46,cancel),(7,tie),(7,half),(14,early)]


def large():
    G=second().primitive()[1]
    L=first().primitive()[1]
    assert degree(G)==60 and degree(L)==176
    assert max(j for i,j in G)==16 and max(j for i,j in L)==49
    g,l=rows(G),rows(L)
    assert not any(g[-1][1:]) and not any(l[-1][1:])
    assert sum(abs(x) for row in g for x in row)<2**61
    assert sum(abs(x) for row in l for x in row)<2**145
    return g,l
M2=(h_m*t**3).tr()
