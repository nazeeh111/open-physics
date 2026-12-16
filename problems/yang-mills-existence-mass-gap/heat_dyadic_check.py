"""Rational dyadic and angular controls for the general Christoffel theorem."""
from fractions import Fraction as F
from math import comb, factorial

def multiply(u,v):
    return u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]

def znorm(u):
    return u[0]**2+u[1]**2

def b(t): # m=3
    return 1-2*t*t,2*t-t**3

def phase(t):
    a,c = b(t)
    return (a*(2-3*t*t)+c*4*t) / znorm((a,c))

nchecks = 0
for i in range(-20,21):
    t=F(i,3)
    assert znorm(b(t))==1+t**6
    assert b(-t)==(b(t)[0],-b(t)[1])
    assert 0 < phase(t) <= 6
    for stop in (4,5,6,7):
        # q=2^j(j+1) on [2^j,2^(j+1)), genuine discontinuities.
        n=(2**stop)*(stop+1)
        exponent = {j:2**j*(j+1)//32 for j in range(4,stop+1)}
        degree=3*sum(exponent.values())
        assert 4*degree <= n
        D=2*sum(F(k,2**j) for j,k in exponent.items())
        z=(F(1),F(0))
        size=F(1)
        for j,k in exponent.items():
            for _ in range(k):
                z=multiply(z,b(t/2**j))
            size *= (1+(t/2**j)**6)**k
        assert znorm(z)==size
        assert z[1]**2 <= size*min(1,(3*D*t)**2)
        nchecks+=1
# The dyadic endpoint term at R is bounded even for the discontinuous q.
for ratio in (F(101,100), F(5,4), F(3,2), F(2), F(15,2), F(63)):
    for j in range(2,120):
        qR=ratio**j
        n=qR*ratio
        S=1+sum(ratio**m/F(2**(m+1)) for m in range(j))
        assert S >= n/(ratio**2*2**j)
        assert ratio/F(64) < 1
for n in range(1,70):
    assert sum(F(1,factorial(j)*factorial(n-j)) for j in range(n+1)) == F(2**n,factorial(n))
print(nchecks,"factor/phase cases, 708 discontinuous size controls, 69 factorial sums")
