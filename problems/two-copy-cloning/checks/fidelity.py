"""A relaxation test. No bound on the unrestricted value is inferred here."""
from fractions import Fraction as Q
from math import isqrt
def lower(x):
    assert x>=0
    n=10**16
    y=Q(isqrt(x.numerator*n*n//x.denominator),n)
    assert y*y<=x<(y+Q(1,n))**2
    return y

def poly(s):return s**3-2*s*s-17*s+2
s=Q(51970425,10**7)
assert poly(s)>0 and poly(Q(51970424,10**7))<0
k=Q(77,200)
x=1/(2+k*k)
z=x*k*k
v=k*x-Q(1,1000)
d=Q(3,1000)
wt=(1+v/(x*k))/2
assert 0<wt<1 and (2*wt-1)*x*k==v and 2*x+z==1
assert x*z>v*v and d/4-3*d*d/16>0
u=lower(x/2*(1-3*d/4))
w=lower(x*(Q(1,2)-d/4)+z*d/2+v*d/2+2*lower((x*z-v*v)*(d/4-3*d*d/16)))
r=2*x+4*v
loss=r+16/(s-1)*(u+w)**2-s
assert loss>Q(487,10**7)
print('high weight',wt,'Tr R',r,'root-fidelity lower',u+w)
print('strict excess lower',loss,float(loss))
for a in [k,-k]:
    R=2*x+4*x*a
    # If the sign is fixed, determinant of the swap block vanishes.
    q=lower(x*(Q(1,2)-d/4)+z*d/2+x*a*d/2)
    assert R+16/(Q(51970424,10**7)-1)*(u+q+Q(2,10**16))**2<Q(51970424,10**7)
print('Both original terms of this mixture with this H are strictly below the threshold.')
