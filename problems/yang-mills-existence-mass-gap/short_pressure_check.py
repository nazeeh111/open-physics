"""Exact normal-coordinate and singular-value controls for short Wilson transfer."""
from fractions import Fraction as F
from random import Random

rng = Random(135791113)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mul(a,b):
    return [dot(row,b) for row in a]


def tr(a):
    return list(zip(*a))


def plus(a,b):
    return [x+y for x,y in zip(a,b)]


def minus(a,b):
    return [x-y for x,y in zip(a,b)]


def project(x, rows):
    return mul(tr(rows),mul(rows,x))


def reflector(n):
    u=[rng.randint(1,4)*(-1)**j for j in range(n)]
    return [[(i==j)-F(2*u[i]*u[j],dot(u,u)) for j in range(n)] for i in range(n)]


def tests():
    exact=failed=anisotropy=0
    for m in (4,7,11):
        b=reflector(m)
        v=reflector(m)
        for power in (3,4,5,6):
            r=F(1,4**power)
            sig=[F(1,2**j) for j in range(m)]
            active=[j for j,s in enumerate(sig) if s*s>=16*r]
            projection=[b[i] for i in active]
            def d(z):
                return mul(tr(b),[s*t for s,t in zip(sig,mul(v,z))])
            def k(z):
                return mul(tr(v),[t/s if j in active else F(0)
                                  for j,(s,t) in enumerate(zip(sig,mul(b,z)))])
            def kstar(z):
                return mul(tr(b),[t/s if j in active else F(0)
                                  for j,(s,t) in enumerate(zip(sig,mul(v,z)))])
            def error(z):
                return [a*a/2 for a in z]
            def sample():
                return [r*F(rng.randint(-6,6),6) for _ in range(m)]
            for _ in range(10):
                x,xp,a=sample(),sample(),sample()
                y,yp=plus(x,k(error(x))),plus(xp,k(error(xp)))
                p,q=minus(x,xp),minus(y,yp)
                assert project(plus(a,plus(d(x),error(x))),projection)==project(plus(a,d(y)),projection)
                failed+=project(plus(a,d(x)),projection)!=project(plus(a,d(y)),projection)
                assert (1-r)*dot(q,q)-r*dot(kstar(q),kstar(q))<=dot(p,p)
                assert (1-r)*dot(q,q)-r*dot(kstar(q),kstar(q))>=dot(q,q)/2
                anisotropy+=dot(q,q)>dot(p,p)
                exact+=1
    assert failed and anisotropy
    print("exact singular-coordinate projections and metric bounds",exact)
    print("dropped quadratic failures",failed,"omitted metric-loss failures",anisotropy)


def dyadic():
    # Optimized scales without logarithm loss when H^2 R r>=1.
    for k in range(1,36):
        r=F(1,2**(4*k))
        period=2**k
        side=2**((3*k+1)//2)
        beta=2**(12*k)
        n=side**2*period
        assert beta*r**3==1 and n*r>=1
        assert F(period**4,beta)<=r
        cost=F(0)
        for j in range(2*k+1):
            u=F(1,2**j)
            cost+=(u+F(1,side))**2*(u+F(1,period))/(u*u)+1/(beta*u**6)
        assert cost<24
    print("dyadic covariance and curvature controls",35)


if __name__=="__main__":
    tests()
    dyadic()
