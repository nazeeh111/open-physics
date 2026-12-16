"""Current projection and rate tests, independently of analytic amplification."""
from fractions import Fraction as F
from math import log,exp,sin


# Q=(3/4) (1,k)^T(1,k) on two bands.  The first is the signal input.
for k in [1,3,31,101,1001]:
    c=F(3,4)
    w=1+k*k
    p=F(1,w)
    norm2=c**4*w**3   # ||Q*Q e_0||²
    assert c>=F(1,2)
    assert F(3,16)**2 <= norm2*p
    if k>1000:
        assert p<F(1,10**6)
print("Rank-one compression has fixed signal and vanishing detection probability.")


for nu in [F(1,12),F(1,8),F(1),F(3)]:
    theta=nu/(1+nu)
    alpha0=(1+nu)/(1+2*nu)
    assert nu*(1-theta)==theta
    assert alpha0*(1+theta)==1
    alpha=(1+alpha0)/2
    gamma=(1+alpha*(1+theta))/2
    assert 1<gamma<alpha*(1+theta)
    assert gamma-alpha*(1+theta)<0
    assert 1-alpha0*(1+theta)==0
for n in range(1,30):
    for x in [2,2.11,2.7,3.11,7.3]:
        assert abs(sin(x)/x)**(2*n)<=4.0**(-n)
print("Strict scale window, equality obstruction and 145 sinc tests pass.")


for j in range(1,100):
    d=j/100
    for L in [1.,8.,30.,100.]:
        v=exp(-L/2)
        binary=d*log(d/v)+(1-d)*log((1-d)/(1-v))
        assert binary>=d*L/2-log(2)-1e-13
print("396 two-outcome relative entropy checks pass.")
