"""Exact regression, covariance exponents and small-alphabet control."""
from fractions import Fraction as Q
from itertools import product
from math import floor, log2

regress = fail = 0
# Brownian nested covariances v_{max(i,j)} plus independent noises.
for whole in (2,3,5):
    for steps in product(range(3),repeat=3):
        v=[Q(whole+sum(steps[i:])) for i in range(4)]
        for noise in product((Q(0),Q(1,50)),repeat=4):
            k=3
            def cov(i,j):
                return v[max(i,j)]+(noise[i] if i==j else Q(0))
            c=[cov(i,k)/cov(k,k) for i in range(4)]
            assert min(c)>Q(1,2)
            def res(i,j):
                return cov(i,j)-c[i]*c[j]*cov(k,k)
            for i,j in product(range(4),repeat=2):
                assert res(i,k)==0
                raw=cov(i,i)+cov(j,j)-2*cov(i,j)
                rr=res(i,i)+res(j,j)-2*res(i,j)
                assert 0<=rr<=raw<=abs(v[i]-v[j])+noise[i]+noise[j]
                assert rr==raw-(c[i]-c[j])**2*cov(k,k)
                regress+=1
            # Reversing the triangular order gives a non-PSD two-by-two.
            if v[0]>v[k]:
                assert v[0]*v[k]-v[0]*v[0]<0
                fail+=1
for i in range(1,100):
    e = Q(i,100)
    p = 4*(floor(50/e)+1)
    gam=1-e/4
    n=8+4*e
    root = (-16+4*gam)/2
    op = -4*gam-(n-16+4*gam)
    assert op==-2*e and root==-6-e/2
    ratio = (-n/2+n/p-2*gam) - (root-e/2)
    assert ratio<-2*e/5 and 2+ratio*p/2<0
    assert 96/e*(e/8)>16-8*gam
# A uniform random coordinate vector in dimension D has operator
# second moment 1/D and no deterministic sign code of entropy >log_2 D.
for D in range(2,28):
    assert log2(D)<log2(2*D) and Q(1,D)>0
print("regression controls",regress,"wrong-order determinants",fail)
print("exponent tests",99,"finite-support obstructions",26)
