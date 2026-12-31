"""Small elimination checks for a star with three equal inner masses."""
import sympy as s
x,y,t,j=s.symbols('x y t j')
def num(expr):
 return s.cancel(expr).as_numer_denom()[0]
for ep,et in [(1,1),(-1,-1),(1,-1),(-1,1)]:
 f=ep/t**3;g=et/(t-1)**3
 e=ep*(2-t)*(t-1)**2+et*(1+t)*t**2+(1-2*t)*t**2*(t-1)**2
 if (ep,et)==(-1,1):
  assert s.expand(e+(t-2)*(t+1)*(2*t-1)*(t*t-t+1))==0
  continue
 assert s.degree(s.gcd(e,t**2-t+1),t)==0
 lam=2+g+t*(f-g)
 ratio=(2*(1+f+g)-lam)/lam
 poly=j**4+(4*ratio-8)*j**2+16*(1-ratio)*(2*ratio+1)
 R=s.resultant(e,num(poly),t)
 T=(25*j**4+40*j**2-3248)*(81*j**8-108*j**6-8784*j**4-6720*j**2+415744)**2
 assert s.cancel(R/T) in [64,-64]
 assert s.resultant(e,num(1-16*ratio),t)!=0
print('Collinear tests passed')
f=x**3;g=y**3
h=(1+x**-2-y**-2)/2
L=f+g+f*g
C=num(h*(f-1)+(1-h)*(1-g)+(h-x**-2)*(f-g))
B=s.groebner([L,C,x*y*t-1],t,y,x)
V=2*x**6+3*x**4+2*x**3+3*x**2+2
Y=3*x**5/2+x**4/2+7*x**3/4+3*x**2/4+3*x/2-s.Rational(1,2)
assert B.reduce((x-1)*(x**3+2)*(2*x**3+1)*V)[1]==0
assert B.reduce(4*(x-1)*(y-Y)*(x**3+2)*(2*x**3+1))[1]==0
assert B.reduce((x-1)*(y-x)*(y-1)*V)[1]==0
T=s.rem(2*(1+f+Y**3),V,x)
assert s.degree(s.gcd(T,V),x)==0
assert s.rem(2*(1+x+Y)**3+3*T,V,x)==0
print('Singular force tests passed')
