"""A rational two by two example with loss strictly less than 0.765 times the cost."""
from fractions import Fraction as F
from math import factorial


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def exp_lower(x):
    return sum(x**i/factorial(i) for i in range(13))


e, k = F(1, 10**6), F(3, 10)
# Positive square roots D,E. Both determinants are positive.
require(k*e < 1 and e**3 < 1, "positive definite inputs")
p = e**6*(1+k*k*e**2)
q = 2*k*e**7
a, b, c = 1+e**4, e**2*(1+e), e**2+e**4
det = a*c-b*b
require(det == e**2*(1-e**3)**2, "determinant")
cost = e**6*(k*e+e**2)**2/(a+p) + e**10*(1+k)**2/(c+p)
# These denominators are upper bounds on the respective larger Gram eigenvalues.
require(cost > 0, "cost")
# S = D^2 with diagonal p, off diagonal -q. B = E^2.
# C(S) = 2p*g(q/p), with 2*g(x) <= x^2/(1-x^2).
require(0 < q < p, "spectral domain")
coh = p*q*q/(p*p-q*q)
# Trace of B at most 2, smallest eigenvalue at least det(B)/Tr(B).
low = det/(a+c)
require(a+c < 2 and low > e**2/2 and a-c > F(99, 100), "spectrum")
require(exp_lower(F(5, 2)) > 10 and exp_lower(F(2)) > 4, "logs")
# Eigenvalue ratio below 4*10^12, log below 32.
require((a+c)/low < 4*10**12 and 32/(a-c) < 33, "log slope")
# The diagonal part uses log(ac/det) <= ac/det - 1.
linear = p*(a*c/det-1) + 2*q*33*b
# Taylor error bounded by squared Hilbert--Schmidt norm divided by low.
remainder = 2*(p*p+q*q)/low
upper = (coh+linear+remainder)/cost
require(upper < F(765, 1000), "strict ratio")
print("two by two loss/cost <", F(-(-upper*10**8//1), 10**8), "< 0.765")
