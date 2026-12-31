"""Symbolic checks for infinity.md and two-zeros.md. Requires SymPy 1.14.
Run here with Python, SymPy 1.14 and the command python3 -B check_infinity.py.

These checks concern the scalar equalities only. They do not verify valuation,
genericity, compactness, field-extension, or analytic continuation arguments.
"""
from sympy import Matrix, Rational as Q, symbols, diff, cancel, expand, simplify, I
def zero(x):
    y = cancel(expand(x))
    if y != 0:
        assert simplify(y) == 0, y

m1,m2,m3,m4,z,B,r,s,U = symbols("m1 m2 m3 m4 z B r s U", positive=True)
a=m1+m2
b=m1+m3
A=m1*m2
C=m1*m3
omega_sq = a/B**3
alpha,beta=m2/a,m1/a
F,Fd = symbols("F Fd")
zero(diff((A/(U-z*F))**2,z).subs(z,0) - 2*(A/U)**3*F/A)
# Differentiating u^2 = z^2 r^2 three times and using the force
# -a r^-3 u gives exactly the stated internal term.
zero(-2*a*(diff(r**-3,r)*r**2+2*r**-3*diff(r**2,r))-2*a*diff(1/r,r))
# At a double zero multiply both sides by S^(3/2), and check factor two.
T=symbols("T",nonzero=True)
for mj in [m3,m4]:
    for w,delta,sigma in [(m1*mj,alpha,-mj),(m2*mj,-beta,mj)]:
        S=-delta*T*omega_sq/2
        lhs=-12*B**3*w*S/A
        rhs=-3*sigma*T
        zero(lhs-2*rhs)
        assert simplify(lhs-rhs) != 0
# The inertia projection and determinant.
p,q,x,y,d=symbols("p q x y d")
G=Matrix([[0,p,q],[p,x,d],[q,d,y]])
zero(G.det()+p**2*y-2*p*q*d+q**2*x)
d0=((a+m4)*x/m4 + (a+m3)*y/m3)/2
zero((a*m3*x+a*m4*y+m3*m4*(x+y-2*d0)))
zero(G.det().subs({d:d0,q:p}).subs(y,-m3*x/m4))
# Two adjacent units. Use independent formal product terms to recover signs.
Cu,Cv=symbols("Cu Cv")
dC,K=Cu+Cv,Cu-Cv
zero(2*dC+K-3*Cu-Cv)
zero(2*dC-K-Cu-3*Cv)
X,dX=symbols("X dX")
p=A/U
q=C/U
lam=m3/(p**2*q**3)
zero(lam-m2/(p**3*q**2))
zero(diff(((1-X)/q)**3,X)*dX/q**0*m3/p**2+3*lam*(1-X)**2*dX)
zero(diff((X/p)**3,X)*dX*m2/q**2-3*lam*X**2*dX)
for j,k,e1,e2 in [(1,1,-1,Q(-15,4)),(1,-1,-3,Q(-35,4)),(2,0,-3,-12)]:
    ell=Q(j+2,2)
    a1=Q(-j*(j+1)*(j+2),2*(2*j+k))
    a2=ell*(ell+1)*(ell+2)/(-3*ell+2*j-k)
    assert a1 == e1 and a2 == e2 and a1!=a2
# One weak pole. Keep length scaling L=z^delta independent of z, so z/L=z^eta.
L,l,H,J,Jd,t=symbols("L l H J Jd t",positive=True)
rstar=A/U
rweak=rstar/(1-(C*L/l+z*F)/U)
zero(diff(rweak**2,L).subs({z:0,L:0})-2*rstar**2*C/(U*l))
zero(diff(rweak**2,z).subs({z:0,L:0})-2*rstar**2*F/U)
zero(diff(rweak**-3,z).subs({z:0,L:0})+3*rstar**-3*F/U)
P=rstar**2+L*J
f=P**Q(-3,2)
zero((-2*a*z**2*(diff(f,J)*P+2*f*diff(P,J))*Jd/L**3)+a*(z/L)**2*f*Jd)
# Critical weak-pole system, including the exceptional double root.
mu,cc,tt=symbols("mu cc tt", nonzero=True)
for j,sgn in ((1,1),(1,-1),(2,0)):
    ell=Q(j+2,2)
    q1=-2*mu*cc*(2*j-sgn)/(j*(j+1)*(j+2))
    assert simplify(-ell*(ell+1)*(ell+2)*q1 - mu*cc*(3*ell-2*j-sgn))!=0
# Multiply the second equation by the leading square-root coefficient cubed.
q1=-mu*cc/2
zero(diff(tt**-1,tt,3)*tt**3*q1 - mu*3*cc/tt)
# Both physical lengths vanish. Check linearized coefficients of (6).
P,V,W=symbols("P V W",positive=True)
f=P**Q(-3,2)
g=f*(1-L*(W+z*V)*P**Q(1,2))**3
Z=P/(1-L*(W+z*V)*P**Q(1,2))**2
zero(diff(g,L,z).subs({L:0,z:0})+3*V/P)
zero(diff(Z,L,z).subs({L:0,z:0})-2*P**Q(3,2)*V)
zero(diff(f+g,P).subs({L:0,z:0})+3*P**Q(-5,2))
# A concrete complex full-rank two-null test of the Gram conditions.
u=Matrix([1,I,0]);v=Matrix([1,-I,0]);w=Matrix([1,0,I])
for x in (u,v,w): zero(x.dot(x))
assert Matrix.hstack(u,v,w).det()!=0
assert all(x.dot(y)!=0 for x,y in ((u,v),(v,w),(w,u)))
print("PASS: scalar radial derivative, binary double-pole mismatch, Gram determinant and inertia, critical unit ratios, weak-pole rescaling and double root, adjacent-zero linearization, full-rank null vectors.")
