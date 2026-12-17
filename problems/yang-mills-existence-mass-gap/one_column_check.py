"""Finite independent controls for one-column.tex. Standard library only."""

from cmath import exp as cexp
from fractions import Fraction as Q
from itertools import product
from math import cos, cosh, exp, fsum, pi, prod, sin, sinh


def check(statement, message):
    if not statement:
        raise ArithmeticError(message)


def close(left, right, message, eps=2.e-11):
    check(abs(left-right) <= eps * max(1., abs(left), abs(right)), message)


def divisors(xs):
    return [1/prod(v-w for w in xs if v != w) for v in xs]


def exact_responses():
    weight = divisors([Q(i*i) for i in range(1, 6)])
    check(sum(map(abs, weight)) == Q(2, 2835), "limit norm")
    count = 0
    for d, r in product([Q(1, 8), Q(1), Q(9, 5)],
                        [Q(1, 100), Q(1, 3), Q(5, 6), Q(999, 1000)]):
        D = (1-r)**2/(d*d*r)
        S = (1-r*r)/(d*r)
        angles = [Q(j, 7) for j in (-6, -4, 1, 3, 6)]
        lam = [2*(1-z)/(d*d) for z in angles]
        w = divisors(lam)
        response = [2*d*(r*z-r*r)/(1-2*r*z+r*r) for z in angles]
        for x, y in zip(lam, response):
            check(y == S/(D+x) - d, "rational frequency transform")
            poly = S*sum((-x)**k / D**(k+1) for k in range(4)) - d
            check(y-poly == S*x**4 / (D**4 * (D+x)), "Taylor remainder")
        for k in range(4):
            check(sum(b*x**k for b, x in zip(w, lam)) == 0, "annihilator")
        lhs = sum(p*b for p, b in zip(response, w))
        check(lhs == S/prod(D+x for x in lam), "fourth divided difference")
        count += 1
    print(f"PASS {count} exact geometric, cubic and resolvent comparisons")



def transfer_squares():
    t = [Q(1), Q(3, 4), Q(2, 7), Q(0)]
    A = [[Q(2*i+5*j-4, i+j+1) for j in range(4)] for i in range(4)]
    B = [[Q(3*i-4*j+2, i+j+2) for j in range(4)] for i in range(4)]
    pairs = list(product(range(4), repeat=2))
    N = 72
    count = 0
    for a, b, x in product([3, 8, 11], [2, 4, 6], range(0, 19)):
        cross = sum(A[i][j]*B[j][i]*t[j]**x*t[i]**(N-a-b-x) for i, j in pairs)
        U = sum(A[i][j]**2*t[j]**x*t[i]**(N-2*a-x) for i, j in pairs)
        V = sum(B[j][i]**2*t[j]**x*t[i]**(N-2*b-x) for i, j in pairs)
        check(cross**2 <= U*V, "unequal reflected slab powers")
        count += 1
    for b in [1, 3, 6]:
        def f(n):
            return sum((A[i][j]+A[j][i])**2*t[j]**(n-2*b)*t[i]**(N-n-2*b)
                       for i, j in pairs)
        values = [f(n) for n in range(2*b, N-2*b+1)]
        check(values == values[::-1], "reflection through true midpoint")
        for i in range(1, len(values)-1):
            check(values[i-1]+values[i+1] >= 2*values[i], "convex transfer")
    print(f"PASS {count} exact unequal-width Cauchy bounds and three null-mode tests")


def derivatives():
    values = {i: complex(sin(1.23*i), cos(0.74*i))/(i+1) for i in range(1, 31)}
    for z in [cexp(0.9j), 0.81*cexp(-1.8j), cexp(2.31j)]:
        def fourier(f):
            return sum(z**i*c for i, c in f.items())
        g = values
        for n in range(1, 9):
            g = {i: g.get(i+1, 0)-g.get(i, 0) for i in range(1-n, 31)}
            close(fourier(values), fourier(g)/(1/z-1)**n,
                  "one-sided forward difference boundary term")
    print("PASS 24 forward difference identities, including boundary terms")



def mask(J):
    """Laurent coefficients using the five real cosine factors."""
    h = 2*pi/J
    coeff = {0: 1.}
    for k in range(5):
        w = {}
        for j, c in coeff.items():
            for shift, v in [(0, cos(k*h)), (1, -.5), (-1, -.5)]:
                w[j+shift] = w.get(j+shift, 0.) + c*v
        coeff = w
    return [coeff[0]]+[2*coeff[j] for j in range(1, 6)]


def finite_quadratures():
    count = 0
    for J in [24, 29, 32, 63, 77]:
        theta = 2*pi/J
        d = 0.71
        a = theta/d
        W = [prod(cos(r*theta)-cos(l*theta) for r in range(5)) for l in range(J)]
        b = mask(J)
        lam = [4*sin(j*theta/2)**2/d**2 for j in range(1, 6)]
        beta = [x*y for x, y in zip(b[1:], lam)]
        for j in range(J):
            close(W[j], sum(c*cos(i*j*theta) for i, c in enumerate(b)), "mask")
            check(W[j] >= -1.e-12, "weight sign at integer mesh")
        for k in range(4):
            close(0, fsum(x*y**k for x, y in zip(beta, lam)), "zero polynomial")
        for r in [0.31, 0.83, 0.991]:
            # An artificial cyclic segment whose data come from a longer circle.
            def f(l):
                return 1.7 + r**l + r**(4*J+3-l)
            def free(l):
                return (1-l/J)*f(l)
            pos = fsum(W[l]*(free(l-1)+free(l+1)-2*free(l))
                       for l in range(5, J-4))/d
            check(pos > 0, "positive ordered-pair contraction")
            p = []
            for j in range(1, 6):
                u = [cos(j*theta*n) for n in range(J)]
                v = [sin(j*theta*n) for n in range(J)]
                p.append(d/J*fsum(f(abs(m-n))*(u[n]*u[m]+v[n]*v[m])
                                  for m, n in product(range(J), repeat=2)))
            close(-.5*fsum(x*y for x, y in zip(p, beta)), pos,
                  "finite-segment pressure against separated kernel")
            # Nonstationary values at the removed separations, including wrap.
            for l in list(range(4))+list(range(J-3, J)):
                close(fsum(c*cos(j*l*theta) for j, c in enumerate(beta, 1)),
                      0, "nonstationary near-contact coefficient")
            count += 1
    J = 200000
    theta = 2*pi/J
    norm = fsum(abs(mask(J)[j])*(2*sin(j*theta/2)/theta)**2 for j in range(1, 6))
    close(norm, 80, "finite harmonic normalization", 5.e-8)
    print(f"PASS {count} cut segments, both quadratures, endpoint deletion and norm 80")


def maxwell():
    """Independent critical asymptotic via the exact Fourier transform of l^-8."""
    # The continuous scaling integral for the subtracted resolvent is
    # 2 int_0^infty (1+x²)^(-1) dx = pi, with the factor C/7! removed.
    # Verify convergence to that coefficient using the closed Fourier polynomial.
    # With d=1 and lambda = 4sin²(eta/2) the order-six Taylor polynomial follows
    # from eta²=lambda+lambda²/12+lambda³/90+O(lambda^4).
    a2, a4, a6 = -pi**6/945, pi**4/(12*90), -pi**2/(360*6)
    vals = []
    for eta in [0.3, 0.15, 0.075, 0.0375]:
        lam = 4*sin(eta/2)**2
        fourier = (a2*eta**2+a4*eta**4+a6*eta**6+pi*eta**7/5040
                   -eta**8/40320)
        taylor = a2*lam+(a2/12+a4)*lam**2+(a2/90+a4/6+a6)*lam**3
        vals.append(5040*(fourier-taylor)/lam**3.5)
    check(all(abs(u-pi) > abs(v-pi) for u, v in zip(vals, vals[1:])),
          "Maxwell critical remainder convergence")
    check(abs(vals[-1]-pi) < .16, "Maxwell leading coefficient")
    print("PASS Maxwell remainder approaches pi after normalization")


if __name__ == "__main__":
    exact_responses()
    transfer_squares()
    derivatives()
    finite_quadratures()
    maxwell()
