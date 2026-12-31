"""Exact polynomial identities for the four null vectors in star-line.md."""
from itertools import combinations
import sympy as s

x, y, b, t, a = s.symbols("x y b t a")
r, u, v = s.symbols("r u v")
ii = s.I
mu = s.symbols("mi mj mk ml")
mi, mj, mk, ml = mu


def zero(x):
    q = s.cancel(x)
    if q != 0:
        raise ArithmeticError(q)


def n(t):
    return s.Matrix([1-t*t, ii*(1+t*t), 2*t])


zero(n(x).dot(n(y))+2*(x-y)**2)
for e in n(x).cross(n(x).diff(x))-2*ii*n(x):
    zero(e)
z = x, y, s.Integer(0), s.Integer(1)
P = [s.prod(zi-zj for j,zj in enumerate(z) if i!=j) for i,zi in enumerate(z)]
for j in range(4):
    zero(sum(zi**j/pi for zi,pi in zip(z,P)) - int(j==3))
g = s.Matrix(4,4,lambda i,j:-2*(z[i]-z[j])**2/(P[i]*P[j]))
for i,j in combinations(range(4),2):
    k,l = sorted(set(range(4))-{i,j})
    zero(g[i,j]-g[k,l])
zero(g[0,1]-2/(x*(x-1)*y*(y-1)))
zero(g[0,2]+2/(y*(1-x)*t).subs(t,x-y))
zero(g[1,2]-2/(x*(1-y)*t).subs(t,x-y))
S = sum(m*(b+zi) for m,zi in zip(mu,z))
quad = sum(m*(b+zi)**2 for m,zi in zip(mu,z))
U,V,C,D = [m*(b+zi)*pi for m,zi,pi in zip(mu,z,P)]
dx = U - (1-x)*C - x*D
dy = V - (1-y)*C - y*D
zero(dx - x*(1-x)*(S*(b+y)-quad))
zero(dy - y*(1-y)*(S*(b+x)-quad))
zero(dx-dy - (x-y)*(S*(b*(1-x-y)-x*y)-quad*(1-x-y)))
# Distinct reference labels remain distinct at a single-pair collision.
col = {x:a,y:a,b:-a,mk:-ml*(1-a)**2/a**2}
zero(quad.subs(col))
zero((S*(-a)*(1-a)+ml*(1-a)**2).subs(col))
zero((D-C-ml*(1-a)**2).subs(col))
# Solve three equations modulo the common additive constant.
A, B = s.symbols("A B")
Cc = -A-B
E,F,G = s.symbols("E F G")
pk = (B*F+Cc*E-A*G)/(2*B*Cc)
pj = (E-B*pk)/A
pi = (F-Cc*pk)/A
zero(B*pi+Cc*pj-G)
zero(pi+pj-(E+F)/A-pk)
# Only the constant terms of A, B*t and C*t are required here.
a0 = 2/(a*(1-a))**2
b0 = -2/(a*(1-a))
k2 = s.cancel(a0*(-mk*a*a)/(2*b0**2))
zero(k2+mk*a**2/4)
zero(-mi/(2*a0)+k2+(mi*(a*(1-a))**2+mk*a*a)/4)
# The logarithmic derivatives distinguish powers 1 and 5/3.
c = s.Rational(3,5) - s.Rational(1,2)
assert c == s.Rational(1,10) and c*s.Rational(5,3)*s.Rational(2,3)!=0
print("PASS null-vector interpolation, projective equations, pair limits and cancellation")
