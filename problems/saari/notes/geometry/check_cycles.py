"""Exact scalar and generic nonidentity checks in the spatial path/cycle arguments."""
from fractions import Fraction as F
from math import prod
import sympy as s
d=F(4,5)
k=3*d-2
assert 2*k==d
assert -1-2/d**2==F(-33,8)
assert (3*d-6)*(4-(k-2)**2)/(4*k*(k*k-4))==F(27,32)
x=s.symbols("x")
a=x;b=-2-x
# Scalar equations for the two independent large binary directions.
assert s.expand((1+2*a)*(1-b*b)+(1+2*b)*(1-a*a)+6*(a+1)**2)==0
A,B,t=s.symbols("A B t")
K=F(3,2)
assert s.simplify(-6*(1/A+1/B)/(K*(1/A+1/B)))==-4
# Coupled necessary conditions with unequal exponents: compare Galois-norm factors.
for iA,iB in [(2,2),(2,1),(1,2)]:
    assert s.expand((iA**2+iB**2*t)*(iA+iB*t)**2).coeff(t,0)==iA**4
    assert s.expand((iA**2+iB**2*t)*(iA+iB*t)**2).coeff(t,3)==iB**4
m1,m2,m3,m4=map(s.Integer,[2,3,5,7])
aa=[m2/(m1+m2),-m1/(m1+m2)]
bb=[-m4/(m3+m4),m3/(m3+m4)]
tt=[A+B*x for A in aa for B in bb]
W=[u*v for u in [m1,m2] for v in [m3,m4]]
p=prod(tt)
X=[s.cancel(w*w*p/t) for w,t in zip(W,tt)]
R=s.expand(((X[0]+X[1]-X[2]-X[3])**2-4*X[0]*X[1]-4*X[2]*X[3])**2-64*prod(X))
assert s.degree(R,x)==12
assert s.gcd(R,s.diff(R,x))==1
z=s.symbols('z:4')
from itertools import product
N=prod(z[0]+a*z[1]+b*z[2]+c*z[3] for a,b,c in product([-1,1],repeat=3))
X=[v**2 for v in z]
assert s.expand(N-(((X[0]+X[1]-X[2]-X[3])**2-4*X[0]*X[1]-4*X[2]*X[3])**2-64*prod(X)))==0
print("PASS path mismatch, binary ratios, coincident centers, squared norm polynomial and degree-12 squarefree specialization.")
