"""Rational tests for the probes, exact finite tilts and the central example."""
from fractions import Fraction as Q
from itertools import product
from math import factorial


def need(value, context):
    if not value:
        raise ArithmeticError(context)


# The remaining tail of the exponential series is dominated by a geometric sum.
DEG = 28
ELO = sum(Q(1,factorial(j)) for j in range(DEG+1))
EHI = ELO+Q(DEG+2, (DEG+1)*factorial(DEG+1))


def d2(x2,v):
    """Squared modulus of z^2-1 when z has real part x and height v."""
    return (x2-v*v-1)**2+4*x2*v*v


def shift_examples():
    trials = 0
    for p in (4,6,8,12,16,24,32,64,128,256,384,512):
        x2 = Q(p-1,p+1)
        # The actual maximizer of x^(p-1)(x^2-1) is sqrt(x2).
        u = Q(1,p+1)
        v = Q(1,p)
        norm2 = (Q(p,p+1)**p*u)**2
        def ratio(y,w):
            return ((y+w*w)**(2*p)*d2(y,w))/norm2
        need(ratio(1,u)>EHI*EHI, ("endpoint probe",p))
        need((1-u)**2>x2>(1-v)**2, ("horizontal distance",p))
        need(ratio(x2,v)<ELO*ELO, ("actual probe",p))
        trials += 1
    print("displaced probes",trials)


def interior():
    trials=0
    for c,N in product(range(1,9),(4,8,16,31,64,127,256)):
        n=2*N+c
        best=Q(c,n)**c*Q(2*N,n)**(2*N)
        def gain2(u):
            # Squared modulus of x^c(x^2-1)^N at x=i*sqrt(u).
            return u**c*(1+u)**(2*N)
        lower=Q(c,16*n)
        upper=Q(4*c,n)
        need(gain2(lower)<best*ELO**2, ("lower probe",n))
        need(gain2(upper)>best*EHI**2, ("upper probe",n))
        trials+=1
    print("interior probe brackets",trials)


def monotone():
    trials=0
    def clip(x):
        return max(-12,min(12,x))
    for x,y in product(range(-12,13),repeat=2):
        if x>=y: continue
        for u,v in product((0,1,3,5,12),repeat=2):
            # Coordinates are in twelfths. A difference of squared distances
            # has the same sign as the difference of the logarithms.
            theta=Q(y*y+v*v-x*x-u*u,2*(y-x))
            for t in range(-44,45,2):
                diff=(x-t)**2+u*u-(y-t)**2-v*v
                need(diff==2*(y-x)*(t-theta), ("identity",x,y,u,v,t))
                need((clip(t)-clip(theta))*diff>=0, ("sign",x,y,u,v,t))
                trials+=1
    print("unequal-height comparisons",trials)


def envelopes():
    checks=0
    for k in range(2,41):
        # Both ceilings are expressed in units 1/(2k).
        tables=[[max(j,2*c-2*k*(j<c)) for j in range(k)] for c in range(k)]
        best=max(map(sum,tables))
        for a,b in product(tables,repeat=2):
            tilt=[k*(y-x)-(sum(b)-sum(a)) for x,y in zip(a,b)]
            need(sum(tilt)==0,"zero sum")
            ans=sum(max(2*k*x+z,2*k*y-z) for x,y,z in zip(a,b,tilt))
            need(ans==2*k*max(sum(a),sum(b))<=2*k*best,"two-end tilt")
            checks+=1
    print("endpoint adjustments",checks)


if __name__=="__main__":
    shift_examples()
    interior()
    monotone()
    envelopes()
