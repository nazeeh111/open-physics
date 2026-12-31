"""Small scalar identities used in cycle-contact.md."""
from itertools import product
import sympy as s
if not __debug__:
    raise RuntimeError("Assertions are required")

def zero(expr):
    assert s.cancel(expr)==0,s.factor(expr)

x,y,L,H,f,t,A,B=s.symbols("x y L H f t A B")
# One and two contained frequencies. Here t denotes sigma^2.
p,q=-f/(t*L),2*f/(t*H)
Ta1=-f/2
Ta2=f*p/2+(3*A+B)/4
Tv2=-(A+B)/2
W2=(p*f+(A+3*B)/2)/(4*t)
zero(4*Ta2+4*(-2*Ta2+2*p*Ta1)-6*t*L*p**2+3*A+B)
y2=(4*Tv2+2*(A-B)-3*t*H*q**2/2)/(6*t)
x2=-W2-y2
zero((x2+y2/2-L*p**2/4-H*q**2/8).subs(B,-3*A))
# Two equal frequencies, first radial coefficients x,y.
phi2=t*(x*x/L+y*y/H)
zero(phi2/(8*t)-x*x/(8*L)-y*y/(8*H))
# Opposite rotations and a nonreal ratio x^3.
D,c=s.symbols("D c")
b=(D+c)/(1+D*c)
real=1+b**3/D+b*((2*c*c-1)/D-2*c)+b**2*(2*c*c-1-2*c/D)
zero(real-c*(c*c-1)*(D*D+2*D*c+1)**2/(D*(1+D*c)**3))
# With t=(5/2)*omega and omega^2+omega+1=0, test the angular invariant.
w=s.symbols("w")
val=1+5*x/4+x**2/2+x**3/16+s.Rational(147,128)
zero(s.rem(val.subs(x,s.Rational(5,2)*w),w**2+w+1,w))
# For all forbidden signs check nonvanishing with x=1+z, z>0.
z=s.symbols("z")
for a,b,u,v in product([1,-1],repeat=4):
    if a==-b and u==v:continue
    poly=s.Poly(((x*u+v)*b-x**2*(x*a+b)*u).subs(x,1+z),z)
    assert not poly.is_zero and len({s.sign(k) for k in poly.all_coeffs() if k})==1
print('Cycle contact, angular identity and row signs passed')
