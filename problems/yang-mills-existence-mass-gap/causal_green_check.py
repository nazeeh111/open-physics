"""Finite controls for the covariant-to-ordinary Green reduction."""
from fractions import Fraction as Q
from random import Random


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))


def mul(r, x):
    return tuple(r*a for a in x)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def rot(x, t):
    a,b = x
    return ((1-t*t)*a-2*t*b, 2*t*a+(1-t*t)*b) if not t else (
        ((1-t*t)*a-2*t*b)/(1+t*t), (2*t*a+(1-t*t)*b)/(1+t*t))


def covariant():
    rng=Random(8)
    n=0
    missed=0
    for l in (5,9,15):
        for step in range(4):
            x=[(Q(rng.randrange(-8,9)),Q(rng.randrange(-8,9))) for _ in range(l)]
            a=[Q(rng.randrange(6),l*(step+1)) for _ in x]
            z=[Q((j+1)*(l-j),l*l) for j in range(l)]
            d=[sub(x[(j+1)%l],x[j]) for j in range(l)]
            da=[sub(rot(x[(j+1)%l],a[j]),x[j]) for j in range(l)]
            h=[sub(e,f) for e,f in zip(da,d)]
            for j in range(l):
                u,v=x[j],rot(x[(j+1)%l],a[j])
                lhs=dot(da[j],sub(mul(z[(j+1)%l]**2,v),mul(z[j]**2,u)))
                w=sub(mul(z[(j+1)%l],v),mul(z[j],u))
                assert lhs==dot(w,w)-(z[j]-z[(j+1)%l])**2*dot(u,v)
                # d^*d − d_A^*d_A = −d^*h − (d_A−d)^*d_A
                delta=sub(sub(d[j-1],d[j]),sub(rot(da[j-1],-a[j-1]),da[j]))
                div=sub(h[j],h[j-1])
                lower=sub(da[j-1],rot(da[j-1],-a[j-1]))
                assert delta==add(div,lower)
                missed += int(delta!=div)
                n+=1
    assert missed
    print(n,"edge and cutoff identities,",missed,"omitted lower-order terms")


def shells():
    n=0
    for j in range(1,65):
        r=2**j
        delta=Q(1,r*r)
        for order in (1,2):
            direct=Q(0)
            for h in range(j+1):
                s=2**h
                term=(delta**2*s**4)*Q(1,s**(2+order))
                divergence=(s*delta**2*s**4)*Q(1,s**(3+order))
                mixed=(s*delta*s**2*s*delta)*Q(1,s**(2+order))
                assert term==divergence==mixed
                direct+=term
                n+=1
            if order==1:
                assert direct<2*delta/r
            else:
                assert direct==(j+1)*delta/(r*r)
    print(n,"annular powers")


if __name__=="__main__":
    covariant()
    shells()
