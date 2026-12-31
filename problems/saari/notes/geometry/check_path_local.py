"""Exact rational function and leading coefficients in path-local.md."""
from fractions import Fraction as Q
import sympy as s

y, g = s.symbols("y g")
q = 1-y
R = y-g*q
L = 2/y - 2/(q*R)
f = s.factor((2*L - 1/y + 1/q - (1+g)/R)/3)
P = s.factor(-y*q*R*(2*f*f - f.diff(y) - L*f) - 2)
B = s.factor(P/g + 2/g + 2)

def D(a):
    return s.factor(a.diff(y) + f*a)

expr = y*D(D(B)) - q*D(D(P))
bracket = (g+1)**2*y**2 + (-7*g**2-2*g+5)*y + 6*g**2-75*g
assert s.cancel(expr + 4*(g+1)**2*bracket/(81*g*R**2)) == 0
p, b = Q(1,3), Q(-2,3)
assert (-b**2*b*(b-1), (2-2*p**2)*p*(p-1)) == (Q(-40,81),Q(-32,81))
print("PASS critical path, both shrinking and unit ends")
