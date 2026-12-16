"""Geometry and sign tests for the two-diagonal cylinder argument."""
from fractions import Fraction as F
from itertools import combinations, product
from math import asin, asinh, atan, sin, sinh, pi
from cmath import tan, log
def sep(x,y):
    return min((x-y)%1,(y-x)%1)

cases=0
for m in (17,32,41,64,81,128):
    for j in range(1,m//2+1):
        d=F(j,m)
        for small,sgn in product((2,4,15),(-1,1)):
            if d<=F(1,4):
                a=(1-F(1,small))*d
                b=F(1,8)
                offsets=[F(1,2)]
            else:
                a=b=F(1,16)
                offsets=[F(1,8)+i*F(1,128) for i in (-1,0,1)]
            for w in offsets:
                for v in (F(1,160),-F(1,160)):
                    fixed=[F(0),sgn*w,d+sgn*(w+v)]
                    assert all(sep(x,y)>0 for x,y in combinations(fixed,2))
                    lo,hi=d-a,d+b
                    assert all(not (lo<=z%1<=hi) for z in fixed)
                    assert (a+b)/2<min(w,w+v)
                    cases+=1
print(cases,"exact projection separation and temporal ordering tests")
badgrid=0
for P,j in product(range(4,65,4),range(1,15)):
    L=P*j*j
    if L%8:
        badgrid+=1
        for denom in (3,5,9,15,27,45):
            assert (F(L,8)*denom).denominator==2
print(badgrid,"instances of the L/8 grid issue")
cases=0
for a,b in product((0.0007,0.005,0.05,0.125,0.25,0.45),(0.125,0.0625)):
    ucrit=(a+b)*asinh(sin(pi*a/(a+b)))/pi
    for c in (-1.1,-0.9,-0.5,0.5,0.9,1.1):
        u=ucrit*c
        z=log(tan(pi*(a+1j*u)/(2*(a+b))))
        assert (2*abs(z.imag)<pi/2)==(abs(c)<1)
        assert abs(abs(z.imag)-atan(sinh(pi*abs(u)/(a+b))/sin(pi*a/(a+b))))<1.e-13
        cases+=1
print(cases,"floating-point conformal aperture comparisons")

# Take t=1, energies j log 2. The integrated weight times log 2
# is rational off diagonal. Its product with j-i is the Gibbs difference.
cases=0
for d in range(2,16):
    weights=[F(1,2**j) for j in range(d)]
    normal=sum(weights)
    for i,j in product(range(d),repeat=2):
        if i==j:continue
        m_log2=F(1,2**i)*(1-F(1,2)**(j-i))/(j-i)/normal
        rhs=(weights[i]-weights[j])/normal
        assert m_log2*(j-i)==rhs and m_log2>0
        assert m_log2*(j-i)!=-rhs
        cases+=1
print(cases,"exact off-diagonal Kubo sign checks")
cases=0
for l in range(1,8):
    for P in (4,8,12,16):
        Q=3**l
        for shift in (F(1),F(2,3),F(17,9)):
            m=3**(l+2)
            temporal=4*shift
            assert all((r*temporal/m*3**(l+4)).denominator==1 for r in range(m))
            assert (F(P,2*Q)*Q).numerator%2==0
            assert F(P,2*Q)*2*Q==P
            cases+=1
print(cases,"equal-time reflection-grid checks")
