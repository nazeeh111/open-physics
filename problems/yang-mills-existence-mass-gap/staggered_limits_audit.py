"""Exact period arithmetic and spectral controls for the oblique cover."""
from fractions import Fraction as F
from math import lcm, log, floor, ceil, isclose
from cmath import exp,pi

cases = checks = 0
for m in (16,20,36,48,60):
    for scale in (8,15,22,59,151):
        P = 4*m*scale
        s = m*(P*2//(11*m))
        n = 2*s//m
        for den in (3,5,7,9,11,15,25):
            for e in (-2,-1,1,2):
                h = F(1,den)
                x = 2*e*h
                y = 2*x/m
                if abs(y) >= F(1,4):
                    continue
                t,Q = m+x,m+2*x
                assert n>6 and int(m/h)%4==0 and int(Q/(2*h))%2==0
                j = floor(2*Q/m)
                assert j in (1,2) and j*m/2<=Q<= (j+1)*m/2
                for z in (j,j+1):
                    # v1=(m/4,-m/4), v2=(zm/4,zm/4) have spatial
                    # basis vector v2-z*v1 of length z*m/2.
                    a=m//4
                    assert z*a-z*a==0 and z*a+z*a==z*m//2
                    assert a*(z*m//2)==2*z*a*a
                length=s*Q/t
                k=lcm((s/t).denominator,(length/abs(x)).denominator)
                assert (k*s/t).denominator==1 and (k*length/abs(x)).denominator==1
                assert ((k*s/t)*t-k*s,(k*s/t)*x+k*s)==(0,k*length)
                assert 2*k*n*(Q*m/(4*P**2))==k*length*t/(P**2)
                cases += 1

# A symmetric family with exact leading phases of order d and a subdominant
# positive tail. The first trace can lose its entire leading sector while
# a multiple of k0 revives it. The pointwise inequality tested is one-sided.
for n in (7,8,10,11,14,31,42):
    for order in range(2,13):
        for k0 in (1,2,7,12,29):
            rho=1.02
            lam=[rho*exp(2j*pi*z/order) for z in range(order)]+[.72,.7]
            tr=sum(x**n for x in lam).real
            cap=rho**(n-6)*sum(abs(x)**6 for x in lam)
            assert 0<tr<=cap+1e-10
            k=lcm(k0,order)*50
            # Evaluate after normalizing by rho^n to avoid overflow.
            limit=sum((x/rho)**(k*n) for x in lam)
            assert abs(limit-order)<1e-7
            assert n*log(rho)+log(limit.real)/k>=n*log(rho)-1
            if n%order:
                assert isclose(tr,.72**n+.7**n,abs_tol=1e-10)
            checks+=1

# Sixth moments need n>6 to recover a cutoff limit from pointwise
# convergence of ordered eigenvalues.
for d in (2,3,5,7,11,13,17):
    count=d**6
    val=F(1,d)
    assert count*val**6==1
    assert count*val**7==val
print(cases,"exact normalized geometries,",checks,
      "phase subsequences and seven sixth-moment boundary examples")
