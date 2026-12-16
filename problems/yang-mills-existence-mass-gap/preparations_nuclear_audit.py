"""Scalar and genuine noncommuting two-level checks for vacuum preparation."""
from fractions import Fraction as F
from math import exp,log,sqrt

tested=bad=noncomm=0
for j in range(1,20):
    p=j/20
    ent=-p*log(p)-(1-p)*log(1-p)
    for k in range(11):
        c=k/10 # squared cosine of angle between energy and rho bases
        r11=p*c+(1-p)*(1-c)
        r22=1-r11
        for betaE in (0,.1,.5,1,3,9):
            y=exp(-betaE)
            # Two singular values of diag(1,y) sqrt(rho).
            trnorm=sqrt(r11+y*y*r22+2*y*sqrt(p*(1-p)))
            traced=((c+y*(1-c))*sqrt(p)
                   +(1-c+y*c)*sqrt(1-p))
            bound=exp(ent/2-betaE*r22)
            assert trnorm+1e-12>=traced and traced+1e-12>=bound
            bad+=int(trnorm+1e-12<exp(ent-betaE*r22))
            noncomm+=int(trnorm>traced+1e-8)
            tested+=1
assert bad and noncomm

count=0
for c in range(1,10):
    for i in range(1,2*c+1):
        a=F(i)
        energy=a*a/(6*c)
        info=a**3/(18*c**3)
        assert info-F(a,6*c**2)*energy==a**3/(36*c**3)
        assert info/2-F(a,12*c**2)*energy==a**3/(72*c**3)
        count+=1

# Repeated slopes -7 then -3 have mean -4 over four periods, B(0)=0.
# Supremum A at integer times equals max of B(u), A(u-1)-N.
slopechecks=0
for n in range(6,27):
    b=0
    envelope=0
    length=F()
    for u in range(1,241):
        decay=7 if u%4==1 else 3
        diff=envelope-b
        if diff>0:
            length+=min(F(1),F(diff,n-decay)) if n>decay else 1
        elif decay>n:
            length+=1
        b-=decay
        envelope=max(b,envelope-n)
        assert (n-3)*length+3*u<=-envelope<=-b
        slopechecks+=1
print("trace checks, strict noncommuting, doubled-entropy failures",
      tested,noncomm,bad)
print("response constants and envelope intervals",count,slopechecks)
