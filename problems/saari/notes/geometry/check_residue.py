"""Exact replay of the fast linear residue in all-adjacent.md.
Run here with Python, SymPy 1.14 and the command python3 -B check_residue.py.
"""
from sympy import symbols, Rational, diff, simplify, expand, integrate

p,s,K,c0,c1,k=symbols("p s kappa c0 c1 k", nonzero=True)
H=Rational(1,2)
C=c0+c1*p
D=lambda x:s*diff(x,p)
f=p**(-3*H)
rhsP=2*K*(D(f)*C+f*(2*D(C)+k*s))
rhsQ=-2*K*(D(f)*C+f*(2*D(C)-k*s))
def primitive(x):
    return integrate(expand(x),p)/s
P=primitive(primitive(primitive(rhsP)))
Q=primitive(primitive(primitive(rhsQ)))
for rhs,sol in [(rhsP,P),(rhsQ,Q)]:
    assert simplify(D(D(D(sol)))-rhs)==0
assert simplify(P-K/s**2*(-8*c0*p**H-Rational(16,3)*(c1/2+k)*p**(3*H)))==0
assert simplify(Q-K/s**2*(8*c0*p**H+Rational(16,3)*(c1/2-k)*p**(3*H)))==0
f1=diff(f,p)*P
g1=diff(f,p)*Q
assert simplify(g1+f1-16*K*k/(s**2*p))==0
assert simplify(g1-f1-K/s**2*(-24*c0/p**2-8*c1/p))==0
rhs=expand(2*K*(D(g1+f1)*C+2*(g1+f1)*D(C)+(g1-f1)*k*s))
assert simplify(rhs.coeff(p,-1)-16*K**2*k*c1/s)==0
assert simplify(rhs.coeff(p,-2)+80*K**2*k*c0/s)==0
for sign in (-1,1):
    assert simplify(rhs.coeff(p,-1).subs(k,sign*c1))!=0
for power in (0,1,2):
    assert D(D(D(p**power)))==0
print("PASS: forced half powers, integer terms, simple and double poles, and nonvanishing in both orientations.")
