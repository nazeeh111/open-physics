"""Exact rational checks for infrared-density.tex.

A and R are differential expressions on the open positive s-axis.
Monomials here test differential identities only. Integration in a
physical spectral measure or exponentiation of a charge is not assumed.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial


def poly(p, x, n=0):
    return sum(c*Q(factorial(i), factorial(i-n))*x**(i-n)
               for i, c in enumerate(p) if i >= n)


def deriv(p):
    return [i*c for i, c in enumerate(p)][1:]


def mul(p, q):
    z = [Q(0)] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            z[i+j] += a*b
    return z


def A(p):
    return [(i+Q(1, 2))*c for i, c in enumerate(p)]


def R(p):
    return [Q(i*i, 2)*c for i, c in enumerate(p)][1:]


def times_s(p):
    return [Q(0)]+p


def check_radial(p, x):
    u = mul(p, p)
    ax = poly(A(p), x)
    g = mul(A(p), A(p))
    ds = deriv(times_s(u))
    flux = deriv(times_s(ds))
    w = poly(g, x) - poly(flux, x)/4
    wprime = poly(g, x, 1) - poly(flux, x, 1)/4
    assert poly(ds, x) == 2*ax*poly(p, x)
    assert wprime == ax*poly(R(p), x)-poly(R(A(p)), x)*poly(p, x)
    value, slope, curvature = (poly(u, x, n) for n in (0, 1, 2))
    assert -value*(x*slope+x*x*curvature) + (x*slope)**2 == 4*w*value
    assert poly(g, x) == ax**2
    for v in [[Q(0), Q(1)], [Q(3), Q(-4), Q(1), Q(7)]]:
        assert poly(A(mul(v, p)), x) - poly(mul(v, A(p)), x) == x*poly(v, x, 1)*poly(p, x)
        lhs = poly(R(mul(v, p)), x)-poly(mul(v, R(p)), x)
        rhs = ax*poly(v, x, 1)+x*poly(v, x, 2)*poly(p, x)/2
        assert lhs == rhs


def constants():
    # Integral q(4+2q-q^2)sqrt(1-q) dq. Substitute y=sqrt(1-q).
    q = [Q(1), Q(0), Q(-1)]
    z = [Q(4), Q(0), Q(0), Q(0), Q(0)]
    for j, v in enumerate(q):
        z[j] += 2*v
    for j, v in enumerate(mul(q, q)):
        z[j] -= v
    beta = sum(2*v/(3+j) for j, v in enumerate(mul(q, z)))
    next_beta = sum(2*v/(3+j) for j, v in enumerate(mul(mul(q, q), z)))
    assert next_beta == Q(512, 693)
    assert next_beta*factorial(11)/(beta*factorial(9)) == 64
    assert beta == Q(80, 63)
    assert beta*factorial(9)/4 == 115200
    assert beta*factorial(9)/4/960 == 120
    # J bound. Remove pi^2 from the three-dimensional radial integral.
    gamma_nine_halves = Q(1)
    for j in (1, 3, 5, 7):
        gamma_nine_halves *= Q(j, 2)
    factor = gamma_nine_halves * 2**8 / factorial(5)
    assert factor == 14 and factor/2/6 == Q(7, 6)
    for n in range(9):
        # K(R)=R^(1-n) gives k(r)=6 r^(-n)/(n+6).
        assert Q(6, 6+n)*Q(7, 6) == Q(7, 6+n)


if __name__ == "__main__":
    trials = 0
    for a, b, d in product(range(-3, 4), range(-2, 3), range(2, 11)):
        check_radial([Q(a), Q(-1), Q(b), Q(1)], Q(1, d))
        trials += 1
    constants()
    print("Passed", trials, "radial polynomial trials and both integral constants.")

