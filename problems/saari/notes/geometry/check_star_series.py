"""The possible coincidences at d=1 in star-fast.md. Only rational arithmetic."""
from fractions import Fraction as Q
from math import prod
import sympy as sp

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



def roots(a):
    k,w=sp.symbols("k w")
    poly=(w+1)**2-8*k**3*(w-1)
    L=-16*k**3+k*(1-3*w)
    M=(2+k)*(1-3*w)
    F2=-k*(2+k)*w*(3-w)**2
    h=sp.Rational(1,2)
    rho=(a+2)*(a+h)/(a*(a+3*h))
    c=sp.rem((L+M)**2*rho-(L*M-F2)*(rho+1)**2,poly,w)
    A=sp.Poly(c.coeff(w,1),k)
    B=sp.Poly(c.subs(w,0),k)
    assert A.gcd(B).degree()==0
    g=sp.Poly(sp.cancel(A.as_expr()**2*poly.subs(w,-B.as_expr()/A.as_expr())),k)
    assert g.degree()==17 and g.count_roots(1,sp.oo)==1
    ((u,v),n),=g.intervals(inf=1,eps=sp.Rational(1,10**110))
    assert u>1 and n==1
    x=I(I(u).l,I(v).h)
    def ev(p):
        y=I(0)
        for t in p.all_coeffs():y=y*x+Q(t)
        return y
    y=-ev(B)/ev(A)
    assert I.D<y.l<y.h<3*I.D
    L=-16*x**3+x*(1-3*y)
    M=(2+x)*(1-3*y)
    l=(L+M)/(1+Q(rho))
    b=((M-l)/(l-L)).sqrt()
    assert b.h<I.D
    return x,y,b

def solve(A,B,C1,D,R,T):
    den=A*D-B*C1
    return (R*D-T*B)/den,(T*A-R*C1)/den

def conv(U,V,n):return sum((x*V[n-j] for j,x in enumerate(U) if 0<=n-j<len(V)),C(0))

def power(U,n,f):
    if n==0:return C(1)
    return sum((U[j]*power(U,n-j,f)*((f+1)*j-n) for j in range(1,n+1)),C(0))/n

def test(a):
    k,w,h=roots(a)
    g=C((1+I(2)/k).sqrt())
    z=C(0,h)
    k=C(k)
    labels=[-z-1/g,z-1/g,2/(k*g)]
    other=[-1+z/g,1+z/g,-2*z/(k*g)]
    slopes=[(other[i]-other[j])/(labels[i]-labels[j]) for i,j in [(0,1),(0,2),(1,2)]]
    a=Q(a)
    A,B=-a,2+a
    F=lambda x:x*(x-Q(3,2))
    l,r=-F(A),-F(B)
    # Solve sum phi = 0, sum phi/t = l, sum phi*t = r.
    d,e,f=slopes
    m,n=solve(1/d-1/f,1/e-1/f,d-f,e-f,C(l),C(r))
    weights=(m,n,-m-n)
    def calc(p,zeta,index):
        # u minus, v minus, u plus, v plus after leading powers are removed
        b,c=C(-2*a-3),C(2*a+1)
        P=sum((u/t**2 for t,u in zip(slopes,weights)),C(0))
        Qm=sum((u*t**2 for t,u in zip(slopes,weights)),C(0))
        i,j=solve(C(F(A+1)-l/2),C(-3*l/2),C(-3*r/2),C(F(B+1)-r/2),
                  P*c*Q(3,2),Qm*b*Q(3,2))
        vec=[[C(1),i],[C(0),b],[C(0),c],[C(1),j]]
        forcing=i+zeta*b
        def coefficient(n):
            L=[C(0),C(0),C(0)]
            u=C(0)
            for t,wt in zip(slopes,weights):
                x=[p0+t*p1 for p0,p1 in zip(*vec[:2])]
                y=[p0/t+p1 for p0,p1 in zip(*vec[2:])]
                base=[C(1)]+[conv(x,y,r0) for r0 in range(1,n+1)]
                k1=wt*power(base,n,Q(-3,2))
                L=[L[0]+k1/t,L[1]+k1,L[2]+k1*t]
                u+=2*wt*power(base,n,Q(-1,2))
            return L,u
        extra=[[0,0,0,0],[0,0,0,0],[0,0,-p/2,-p*zeta/2],
               [0,0,p*forcing*Q(3,4),0]]
        for n in range(2,index+1):
            force=[None]+[coefficient(q)[0] for q in range(1,n+1)]
            rhs=[C(v) for v in extra[n]]
            for k1 in range(1,n+1):
                u,v,w=force[k1]
                for x in (0,2):
                    rhs[x]-=u*vec[x][n-k1]+v*vec[x+1][n-k1]
                    rhs[x+1]-=v*vec[x][n-k1]+w*vec[x+1][n-k1]
            b2,c2=solve(C(F(A+n)-r/2),C(-3*l/2),C(-3*r/2),C(F(B+n)-l/2),rhs[1],rhs[2])
            if n==2:
                i2,j2=solve(C(F(A+n)-l/2),C(-3*l/2),C(-3*r/2),C(F(B+n)-r/2),
                            rhs[0]+P*c2*Q(3,2),rhs[3]+Qm*b2*Q(3,2))
            else:i2=j2=C(0)
            for v,x in zip(vec,(i2,b2,c2,j2)):v.append(x)
        return coefficient(index)[1]+(p if index==2 else -p*forcing/2)
    u=calc(C(0),C(0),2)
    p=u/(u-calc(C(1),C(0),2))
    v=calc(p,C(0),3)
    zeta=v/(v-calc(p,C(1),3))
    X,Y,Z=[m**2*(u/t-zeta)**2/t for m,t,u in zip([C(1),C(1),k],labels,other)]
    norm=(X+Y-Z)**2-4*X*Y
    print('a',a,'k',k.r,'w',w,'h',h,'remote',p,'ratio',zeta,'square test',norm,flush=True)
    low,mid=(1045,134379) if a==2 else (1024,2175228)
    assert low*I.D<1000*k.r.l<=1000*k.r.h<(low+1)*I.D
    assert mid*I.D<norm.r.l<=norm.r.h<(mid+1)*I.D

if __name__=='__main__':
    test(sp.Integer(2))
    test(sp.Rational(7,2))
