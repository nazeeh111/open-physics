"""Checks including the finite-P normalization and terminal harmonic term."""
from fractions import Fraction as Q
from math import comb, cosh, exp, log
widths = failure = angular = 0
for P in range(104, 244, 4):
    for u in range(1, 7):
        p = 2*((P + 2*u - 1)//(2*u))
        for q in (27, 81, 243, 729):
            v = Q(P, p)
            n = Q((P*q)//p, q)
            assert 0 <= u-v <= Q(2*u*u, P)
            assert 0 <= v-n < Q(1, q)
            assert Q(1,p)+Q(u-v,P)==Q(u,P)
            if v != n:
                failure += Q(1,p)+Q(u-n,P)>Q(u,P)
            widths += 1

def h(i,n):
    return 1-Q(sum(comb(n,j) for j in range(i)),2**n)

wrong = 0
for left in range(7):
    for right in range(1,7):
        for center in range(1,6):
            m = left + center + right
            assert 2*(left+center)+2*right==2*m
            for n in range(1,16):
                promoted = [h(i-1,n-1) for i in range(1,right+1)]
                assert promoted[1:]==[h(i,n-1) for i in range(1,right)]
                wrong += promoted[0] > h(1,n-1)
                for i in range(1,max(left,right)+1):
                    assert (h(i,n-1)+h(i-1,n-1))/2==h(i,n)
                angular += 1
harmonic = 0
for eta in (0.001,0.01,0.02,0.1,0.125):
    for j in range(1,1001):
        v = j/20
        assert exp(eta*(log(2)+4+4*v)) <= 1+40*eta*cosh(v)
        harmonic += 1
    assert exp(4*eta*100)/cosh(100) < 1e-20
assert exp(100)/cosh(100) > 1
print("normalizations, double-count failures",widths,failure)
print("angles, non-demotion failures",angular,wrong)
print("harmonic majorant controls",harmonic)
