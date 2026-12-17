"""Exact elimination for a path and a disjoint edge.

The only indeterminates used below are t and z. In the nonsymmetric
case the equations reduce to a quadratic in z^2. The elimination of its
root uses two linear remainders and univariate polynomial gcds.
"""
from itertools import permutations
from math import gcd
from three import check


class Poly(dict):
    """Sparse bivariate integer polynomials, indexed by exponents of t,z."""

    def __init__(self,d=0):
        if isinstance(d,int):
            d={(0,0):d}
        super().__init__((k,v) for k,v in d.items() if v)

    def __add__(self,q):
        v=self.copy()
        for k,b in Poly(q).items():
            v[k]=v.get(k,0)+b
        return Poly(v)

    __radd__=__add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})

    def __sub__(self,q):
        return self+(-q)

    def __rsub__(self,q):
        return -self+q

    def __mul__(self,q):
        q=Poly(q)
        v={}
        for (i,j),a in self.items():
            for (u,w),b in q.items():
                k=i+u,j+w
                v[k]=v.get(k,0)+a*b
        return Poly(v)

    __rmul__=__mul__

    def __pow__(self,n):
        p=Poly(1)
        for _ in range(n):
            p=p*self
        return p

    def primitive(self):
        if not self:
            return self
        scale=gcd(*self.values())*(1 if self[max(self)]>0 else -1)
        return Poly({k:v//scale for k,v in self.items()})

    def part(self,j):
        return Poly({(k,0):a for (k,l),a in self.items() if l==j})

    def odd(self,b):
        return Poly({(k,l-b):a for (k,l),a in self.items() if l%2==b})


t=Poly({(1,0):1})
z=Poly({(0,1):1})


def remainder(a,b,axis=0):
    # Pseudo-division. For the z direction the divisor has a constant
    # leading coefficient. For the t direction both polynomials are univariate.
    deg=lambda p:max(k[axis] for k in p)
    check(b and (axis or all(j==0 for i,j in set(a)|set(b))),'division ring')
    h=deg(b)
    i=(0,h) if axis else (h,0)
    check(b.get(i) and sum(k[axis]==h for k in b)==1,'leading term')
    while a and deg(a)>=h:
        k=deg(a)
        c=a.part(k) if axis else Poly(a[k,0])
        a=(a*b[i]-b*c*(z if axis else t)**(k-h)).primitive()
    return a


def common(a,b):
    while b:
        a,b=b,remainder(a,b)
    return a.primitive()


def determinant(rows):
    d=Poly()
    for p in permutations(range(4)):
        a=Poly(1)
        for i,j in enumerate(p):
            a*=rows[i][j]
        n=sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        d+=(-1)**n*a
    return d


def matrices(z,D,d):
    X,Y=t+z,t-z
    def side(x,y):
        L=2*x+2-y
        T=L*y
        a=(12+4*x-y)*d-3*D*T
        f=3*x*D*T-d*(T+2*L+y)
        u=3*(1-2*t)*D*T+2*d*(T+2*y)
        return T,a,f,u
    T,a,f,u=side(X,Y)
    U,b,g,v=side(Y,X)
    r=(4*t-1-4*z*z)*D-4*d
    rows=[[2*(f-X*a),u-(1-2*t)*a,0,a-3*D*T],
          [v-(1-2*t)*b,2*(g-Y*b),3*D*U-b,0],
          [0,3*D*T*r,2*D*f,D*u],
          [-3*D*U*r,0,D*v,2*D*g],
          [-r,r,(1+2*z)*D,(1-2*z)*D]]
    return (X+1)*a-2*f,(Y+1)*b-2*g,rows


def verify():
    # The two equations are linear in the unscaled determinant d.
    F,G,_=matrices(z,Poly(1),Poly(0))
    A,B,_=matrices(z,Poly(0),Poly(1))
    check(F-G==-2*z*(27*(t*t-z*z)+6*t-6) and
          A-B==2*z*(12*t+23),'difference')
    D=5*(t+1)*(t+4)
    d=(9*t+3)*t*(t+2)
    check(F.part(0)==-d and A.part(0)==D,'equal lengths')
    _,_,m=matrices(Poly(),D,d)
    H=common(determinant(m[:4]),determinant(m[1:]))
    check(H==t**4*(2*t-1)*(3*t+1)**2*(t+1)**2*(t+2)**4*(t+4)**4,
          'symmetric case')
    D=12*t+23
    d=27*(t*t-z*z)+6*(t-1)
    Q,Q2,m=matrices(z,D,d)
    N=9*t**4+82*t**3+35*t**2-56*t-40+(-18*t**2-50*t+29)*z**2+9*z**4
    check(Q==Q2 and Q==3*N,'common quadratic')
    def reduce(p):
        h=remainder(p,N,1)
        check(all(j in (0,2) for i,j in h),'parity')
        return h.part(0),h.part(2)
    def norm(h):
        a,b=h
        return 9*a*a-N.part(2)*a*b+N.part(0)*b*b
    def cross(h,k):
        a,b=h
        c,d=k
        return a*d-b*c
    ps=[]
    for j in range(5):
        m1=determinant(m[:j]+m[j+1:])
        # Swapping x,y replaces z by -z and preserves the equations.
        for i in [0,1]:
            p=m1.odd(i)
            if p:
                ps.append(reduce(p))
    h=ps[0]
    H=norm(h)
    for k in ps[1:]:
        H=common(H,norm(k))
        H=common(H,cross(h,k))
    check(H==(2*t+1)*(4*t+3)**2*(t-1)**4*(12*t+23)**6,
          'nonsymmetric gcd')
    at_one=sum((v*z**j for (i,j),v in N.items()),Poly())
    check(at_one==(z**2-1)*(9*z**2-30),'unit t')
    print('one path and one edge excluded by both polynomial gcds')


if __name__=='__main__':
    verify()
