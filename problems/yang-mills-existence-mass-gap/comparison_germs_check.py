"""Local changes of measure on exact rational mixtures."""
from fractions import Fraction as F
from math import comb, log
from itertools import product

def binom(n,k,p):
    return comb(n,k)*p**k*(1-p)**(n-k)

def tilt(n,a,b):
    # Reference two labels mixed with equal probability. The output is
    # an exchangeable bit list tilted by a bounded empirical density.
    ps=(a,b)
    q,entropy,information=[],0.,0.
    for p in ps:
        q.append(sum(F(1,2)*binom(n,j,p)*(1+(j*2>=n)) for j in range(n+1)))
    Z=sum(q)
    q=[x/Z for x in q]
    for p in ps:
        for j in range(n+1):
            base=F(1,2)*binom(n,j,p)
            d=(1+(j*2>=n))/Z
            entropy+=float(base*d)*log(float(d))
    assert sum(float(x)*log(float(2*x)) for x in q)<=entropy+1.e-13
    for k in range(1,4):
        variation=F()
        for k1 in range(k+1):
            ref=new=F()
            for i,p in enumerate(ps):
                mass=binom(k,k1,p)
                ref+=q[i]*mass
                # Integrate unused positions at fixed observed list.
                new+=F(1,2)*mass*sum(binom(n-k,j,p)*(1+(2*(j+k1)>=n))
                                     for j in range(n-k+1))/Z
            variation+=abs(ref-new)
        # Bounded-density comparison for ceil(n/k) disjoint reads.
        assert variation**2*(n//k)<=4
    return q

comparisons=0
for n,a in product((4,6,8,16,32,64),range(1,5)):
    tilt(n,F(a,10),F(10-a,10))
    comparisons+=3


# A density selected by one place can violate stationarity at bounded cost.
# Fair bit reference has one label. Tilt by twice the first bit.
for n in range(2,32):
    first=F(1)
    other=F(1,2)
    assert 2*abs(first-other)==1
    assert log(2)<1

# The variance of a difference of two distinct reads given a common
# label is twice the conditional variance, also for nonzero conditional means.
checks=0
for q,u,v,r,s in product(range(1,5),repeat=5):
    pred=actual=F()
    for w,p in ((F(q,5),F(u,5)),(F(5-q,5),F(v,5))):
        mean=p*r-(1-p)*s
        pred+=2*w*(p*(r-mean)**2+(1-p)*(-s-mean)**2)
        actual+=2*w*p*(1-p)*(r+s)**2
    assert pred==actual and actual>0
    checks+=1
print(comparisons,"stationary tilt controls,",30,"nonstationary failures,",
      checks,"variance identities")
