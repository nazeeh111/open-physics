"""Exact scalar identities in adjacent-boundary.md. Requires SymPy 1.14.
Run here with Python, SymPy 1.14 and the command python3 -B check_adjacent.py.
Checks local differentiation, coefficients and the two connector forms.
It does not certify the arguments about dimension or the Puiseux induction.
"""
from sympy import Matrix, Rational as Q, diff, symbols, expand, cancel, simplify, factor

def zero(expr):
    if hasattr(expr, "rows"):
        for entry in expr: zero(entry)
        return
    residual = cancel(expand(expr))
    if residual != 0:
        residual = simplify(residual)
        assert residual == 0, residual

def vec(name):
    return Matrix(symbols(f"{name}0:3"))

u, v, du, dv, R, S, dR, dS = map(vec, ("u","v","du","dv","R","S","dR","dS"))
m1, m2, rho = symbols("m1 m2 rho", positive=True)
m3 = rho*m2
a, b, kappa = m1+m2, (m1+m3)/rho**3, m2/rho**2
z, H, f, g, df, dg = symbols("z H f g df dg", nonzero=True)
F1 = m2*f*u - m3*g*v/rho**3
F2 = -m1*f*u
F3 = m1*g*v/rho**3
U = H*(F2-F1+z**3*R)
V = H*(F3-F1+z**3*S)
zero(U-H*(-a*f*u+kappa*g*v+z**3*R))
zero(V-H*(b*g*v-m2*f*u+z**3*S))
C = u.dot(v)
dC = du.dot(v)+u.dot(dv)
K = du.dot(v)-u.dot(dv)
zero((U.dot(v)-u.dot(V))/H+(a*f+b*g)*C-kappa*g*v.dot(v)-m2*f*u.dot(u)-z**3*(R.dot(v)-u.dot(S)))
t = symbols("t")
advect = dict(zip([*u,*v,*R,*S,f,g], [*du,*dv,*dR,*dS,df,dg]))
def third(x,dx,ddx,scale):
    dddx = ddx.jacobian(list(advect))*Matrix(list(advect.values()))
    y = x+t*dx+t**2*ddx/2+t**3*dddx/6
    return 6*expand(y.dot(y)).coeff(t,3)/(H*scale)
res_u = 2*kappa*(dg*C+g*(2*dC+K))-2*a*(df*u.dot(u)+4*f*u.dot(du))+z**3*(2*u.dot(dR)+6*du.dot(R))
res_v = -2*kappa*(df*C+f*(2*dC-K))+2*b*(dg*v.dot(v)+4*g*v.dot(dv))/rho**2+z**3*(2*v.dot(dS)+6*dv.dot(S))/rho**2
zero(third(u,du,U,1)-res_u)
zero(third(v,dv,V,rho**2)-res_v)
for sgn in (-1,1):
    zero((res_u+sgn*res_v).subs(z,0)+2*a*(df*u.dot(u)+4*f*u.dot(du))
         -sgn*2*b*(dg*v.dot(v)+4*g*v.dot(dv))/rho**2
         -2*kappa*((dg-sgn*df)*C+2*(g-sgn*f)*dC+(g+sgn*f)*K))

p, w = symbols("p w", positive=True)
qq = p/(1-z*w*p**Q(1,2))**2
gg = p**Q(-3,2)*(1-z*w*p**Q(1,2))**3
zero(diff(qq,z).subs(z,0)-2*w*p**Q(3,2))
zero(diff(gg,z).subs(z,0)+3*w/p)
zero(diff(gg+p**Q(-3,2),p).subs({z:0,p:1})+3)

ell, dL, dw, c = symbols("ell dL dw c", positive=True)
A = ell+t*dL
C0 = c*A**2
g1 = -3*(w+dw*t)*A**Q(-8,3)
Wterm = -((diff(g1,t)*C0+2*g1*diff(C0,t))*A**4/2).subs(t,0)
zero(Wterm-3*c/2*(ell**Q(10,3)*dw+Q(4,3)*dL*ell**Q(7,3)*w))
zero((diff(A**Q(8,3),t,3)*A**4).subs(t,0)-Q(80,27)*ell**Q(11,3)*dL**3)

dp, ddp = symbols("dp ddp")
pjet = p+dp*t+ddp*t**2/2
eq = (w*diff(pjet**Q(3,2),t,3)+2*kappa*c*diff(pjet**Q(-3,2),t)).subs(t,0)
zero(8*p**Q(5,2)*eq/3 - dp*(w*p*(6*p*ddp-dp**2)-8*kappa*c))

l1,l2,l3 = symbols("l1 l2 l3")
zero(Matrix([[0,l1,l2],[l1,0,l3],[l2,l3,0]]).det()-2*l1*l2*l3)
print("PASS: relative forces, K, P/Q third derivatives, sum and difference, critical-rate coefficients, p-jet, connector rank.")
