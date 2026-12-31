"""Elementary coefficient checks for the exceptional adjacent pole."""
from fractions import Fraction as Q
import sympy as s

a, A, m, r, Y, X = s.symbols("a A m r Y X", nonzero=True)
b = 1-a
D = a-s.Rational(1,2)


def zero(x):
    x = s.factor(x)
    if x != 0:
        raise ValueError(x)


# Formal coefficients of (1+t)^{-1/2} and (1+t)^{-3/2}.
def root(t, n):
    return sum(s.binomial(s.Rational(-n,2),j)*t**j for j in range(3))


def coefficient(expr,j):
    return s.cancel(s.expand(expr).coeff(A,j))


# The scaled mass ratio m3/m=(ab)^(3/2) cancels the common scale of f,g.
for k in (1,2):
    y = 2*D*A if k==1 else -A*A/3
    c = A/3
    l = (y+2*b*c)/(a*b)
    n = (y-2*a*c)/(a*b)
    f,g = root(l,3),root(n,3)
    lam=1-b*f-a*g
    B=f-g
    theta=a*f+b*g
    U=a*b*(1-a*root(l,1)-b*root(n,1))
    def case(expr):
        return expr.subs(a,s.Rational(1,2)) if k==2 else expr
    for j in range(k):
        zero(coefficient(case(U),j))
        zero(coefficient(case(lam-B*A),j))
    G = coefficient(case(lam-B*A),k)
    zero(coefficient(case(U),k)-case(a*b)*G)
    zero(coefficient(case(a*b*(g-f)),1)-1)
    zero(coefficient(case(theta),0)-1)
    if k==1:
        zero(G-D/(a*b))
        zero(coefficient(case(B),1)*D+G)
    else:
        zero(G+s.Rational(4,3))
        zero(coefficient(case(lam),2)-4*G)
        zero(coefficient(case(B),1)-3*G)

# Write Q0=L^2/W_*. Normalize the coefficient of the l correction to one.
for k in (1,2):
    j=Q(1,2*k)
    s0=Q(1,k)
    def residual(Q0):
        # Multiply p, v1 and b1 by 1-Q0 to avoid denominators.
        v=-2*Q0
        f=3*(1-Q0)
        t=j*(j-1-2*s0)/k
        c=s0*(s0+1)
        p=(c*(v-f)-t*((k-1)*v+f))/(2*c-t)
        b1=(-p+(k-1)*v+f)/k
        assert j*(j-1-2*s0)*b1==c*(v-f-2*p)
        return -Q(k,2*(k+1))*(2+j)*(1+j)*p+(Q0-3*(2*k+1))/(4*k)
    root_q=residual(Q(0))/(residual(Q(0))-residual(Q(1)))
    assert root_q==[Q(23,7),Q(177,55)][k-1] and not residual(root_q)
    squared=((2*k+1)*root_q-1)**2/(4*k*k*root_q**3)
    assert 0<squared<1
    print("k =",k,"required square ratio",root_q,"squared real bound",squared)
print("PASS both singular mass expansions and first exterior corrections")
