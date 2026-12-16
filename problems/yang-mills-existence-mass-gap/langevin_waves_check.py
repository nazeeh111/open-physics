"""Reproducible controls for Langevin waves, using only Python 3."""

from cmath import exp as cexp
from fractions import Fraction as F
from itertools import product
from math import cos, cosh, sin, sinh, exp, factorial, pi, sqrt


def shift(x,j,s=1):
    return tuple(u + s*(i==j) for i,u in enumerate(x))


def midpoint(e):
    x,j=e
    return tuple(2*y + (i==j) for i,y in enumerate(x))


def adjacent(e):
    x,j=e
    for k in range(4):
        if k==j:
            continue
        for s in (-1,1):
            yield shift(x,k,s),j
            y=x if s>0 else shift(x,k,-1)
            yield y,k
            yield shift(y,j),k


def geometry():
    # Twice the midpoint coordinates avoid division in the incidence check.
    for j in range(4):
        e=((0,)*4,j)
        a=list(adjacent(e))
        assert len(set(a))==len(a)==18
        for f in a:
            assert e in set(adjacent(f))
        d=[tuple(abs(x-y) for x,y in zip(midpoint(e),midpoint(f))) for f in a]
        assert sum(max(x)**2 for x in d)==4*9
        if j==0:
            assert sorted(v[0] for v in d)==[0]*6+[1]*12
        else:
            assert sorted(v[0] for v in d)==[0]*12+[1]*4+[2]*2
    return "72 directed neighbors, weighted rows 3 and 9"


def parabola():
    count=wrong=0
    for theta in (.01,.1,1.,2.,pi,4.,5.,6.20):
        c,s=cos(theta),sin(theta)
        for alpha,delta in product((.001,.02,.1,.3,.8),(1.,.5,.25,-.5,-1.)):
            x=alpha*delta
            phi=-alpha*cos(theta/2)/sin(theta/2)
            linear=-1j*s*sinh(x)
            coefficient=(1-c)*(cexp(1j*phi*delta)-cosh(x))
            assert abs(coefficient-linear)<=x*x*exp(alpha)+1e-14
            wrong+=abs(coefficient+linear)>x*x*exp(alpha)+1e-14
            count+=1
    assert wrong>80
    for p,y,x in product((1+1j,1-3j,10+37j),(-.5,-.2,0,.25,.5),(-5,-1,0,1,5)):
        root=x+1j*y
        assert abs(p*p+root*root)>=(p.real-.5)*abs(p)-1e-12
    return f"{count} coefficient tests, {wrong} reject the opposite tilt, 75 resolvents"


def gaussian():
    # Scalar Gaussian on one periodic time coordinate. The generator
    # acts on linear functions by the circulant precision.
    n=48
    r=12
    vals=[(.02**2+4*sin(pi*k/n)**2,cos(2*pi*r*k/n)) for k in range(n)]
    def step(u):
        return sum(c*(1-cos(u*sqrt(x)))/x for x,c in vals)/n
    for u in (.1,1,3,5,7):
        direct=step(u)
        pairing=sum(c*2*sin(.5*u*sqrt(x))**2/x for x,c in vals)/n
        assert abs(pairing-direct)<1e-11
    assert abs(step(2))<1e-11 and abs(step(18))>1
    # Independent integral-series filter check by midpoint quadrature.
    # The positive kernel below is the iterated sine-kernel expansion.
    for lam,T in product((.1,1.,2.),(.5,1.)):
        for x in (0.,.1,1.,3.):
            def density(r):
                return sum(lam**j*T*(T*T-r*r)**(j-1)/
                           (4**j*factorial(j)*factorial(j-1))
                           for j in range(1,13))
            m=250
            # Simpson quadrature on [0,T] and its even reflection.
            y=sum((1 if i in (0,m) else 4 if i%2 else 2)*
                  density(T*i/m)*cos(x*T*i/m) for i in range(m+1))
            observed=cos(T*x)+2*T*y/(3*m)
            target=cos(T*sqrt(x*x-lam)) if x*x>=lam else cosh(T*sqrt(lam-x*x))
            assert abs(observed-target)<1e-8
    return "5 Gaussian wave identities, 24 positive filter comparisons"


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)


def inv(x):
    return (x[0],-x[1],-x[2],-x[3])


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def adj(x,y):
    return mul(mul(x,y),inv(x))


def holonomy():
    # SU(2) unit quaternions, right trivialization dU U^{-1}.
    basis=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    units=[(F(3,5),F(4,5),0,0),(0,F(5,13),F(12,13),0),
           (F(1,2),F(1,2),F(1,2),F(1,2))]
    count=wrong=0
    for U,V,x,y in product(units,units,basis,basis):
        # Loop viewed at two corners is U V, respectively V U.
        A=mul(U,V)
        X=sub(x,tuple(-z for z in adj(U,y)))
        Y=sub(y,tuple(-z for z in adj(V,x)))
        rhs=sub(X,adj(U,Y))
        assert rhs==sub(x,adj(A,x))
        wrong+=rhs!=sub(x,adj(inv(A),x))
        count+=1
    assert wrong>0
    return f"{count} corner identities, {wrong} reject reversing only the adjoint"


def moments():
    n=0
    for s,x,R in product((F(1,100),F(1,3),F(1)),
                         (F(0),F(1,100),F(1),F(33)),(2,10,34)):
        # q is the fourth root of the minimum with the two constants
        # replaced by positive fourth powers 3^4 and 7^4.
        q=min(3*R**2,7/x**2) if x else 3*R**2
        assert q**4*(s*s+x*x)**4 <= (3*s*s*R*R+7)**4
        n+=1
    for p in (F(1,2),F(1,10),F(1,10**9)):
        # On one selected phase the two marks see a common sign;
        # elsewhere they are independent. Observation errors are
        # conditionally independent given the original signed fields.
        obs=lhs=norm=unweighted=F(0)
        for z,a,b,u,v in product((0,1),(-1,1),(-1,1),(-1,1),(-1,1)):
            mu=(p if z else 1-p)/4
            x,y=a,(a if z else b)
            pu,pv=F(2+u,4),F(2+v,4)
            obs+=mu*pu*pv*z*x*y*u*v/p
            unweighted+=mu*pu*pv*x*y*u*v
            gx,gy=F(z*x,2),F(z*y,2)
            lhs+=mu*pu*pv*gx*gy/p
            norm+=mu*pu*pv*gx*gx/p
        assert obs==lhs==norm==F(1,4)
        assert unweighted==p*obs and obs/p>norm
    assert F(factorial(9),factorial(7))==72
    return f"{n} regularization inequalities, three rare weights, coefficient 72"


if __name__=="__main__":
    for test in (geometry,parabola,gaussian,holonomy,moments):
        print(test())
