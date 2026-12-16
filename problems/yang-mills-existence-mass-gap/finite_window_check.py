"""Finite identities for the coalescing-time spectral test. Standard library."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product


def polynomial(n, dilation):
    """T_n(2*dilation*X-1), from the three-term identity."""
    prev, curr = [F(1)], [-F(1), 2*dilation]
    for _ in range(n - 1):
        out = [F(0)]*(len(curr)+1)
        for i, v in enumerate(curr):
            out[i] -= 2*v
            out[i+1] += 4*dilation*v
        for i, v in enumerate(prev):
            out[i] -= v
        prev, curr = curr, out
    return curr


def direct(n, y):
    """Independent binomial expression from the two characteristic roots."""
    return sum(comb(n, 2*k)*y**(n-2*k)*(y*y-1)**k
               for k in range(n//2+1))


def transfer():
    # A positive transfer with both signs of thermal energy differences.
    # Interpret the time unit as one lattice step.
    p = (F(1), F(1, 2), F(1, 4))
    b = ((2, 3, 5), (-7, 11, 2), (1, 4, -1))
    dilation = F(2)
    terms = list(product(range(3), repeat=2))
    count = 0
    for k, shift in [(1, 2), (1, 1), (2, 1), (3, 1)]:
        L, w = (22 if shift == 2 else 30), 1
        z = sum(t**L for t in p)
        corr = [sum(p[i]**(L-2*w-t)*p[j]**t*b[j][i]**2
                    for j, i in terms)/z for t in range(L-2*w)]
        for n, anchor in product(range(1, 7), (0, 1)):
            width = w+n+shift*k
            assert 2*width+anchor < L
            coeffs = polynomial(n, dilation)
            assert sum(map(abs, coeffs)) == direct(n, 1+2*dilation)
            diff = [sum((-1)**m*comb(2*k, m)*corr[t+m*shift]
                        for m in range(2*k+1))
                    for t in range(anchor, anchor+2*n+1)]
            form = sum(cx*cy*diff[x+y] for x, cx in enumerate(coeffs)
                       for y, cy in enumerate(coeffs))
            rec = summed = backward = F(0)
            for j, i in terms:
                x, y = p[j], p[i]
                v = F(b[j][i])*(y**shift-x**shift)**k
                f0, f1 = v, v*(2*dilation*x-y)
                for _ in range(n-1):
                    f0, f1 = f1, 2*(2*dilation*x-y)*f1-y*y*f0
                rec += f1**2*x**anchor*y**(L-2*width-anchor)/z
                arg = 2*dilation*(x/y)-1
                contrib = (F(b[j][i]**2)*y**(L-2*w)*(x/y)**anchor/z
                           * (1-(x/y)**shift)**(2*k)*direct(n, arg)**2)
                if x > y:
                    backward += contrib
                summed += contrib
            assert rec == summed == form and form > 0
            if (n, anchor, shift, k) == (6, 1, 2, 1):
                assert backward > form*F(99999999, 100000000)
            count += 1
    return count


def laguerre():
    tests = 0
    # Gaussian moments in the half-line normalization exp(-x) dx.
    def coeff(j, k):
        return F((-1)**k*comb(j, k), factorial(k))
    for m in (1, 5, 12, 25):
        for y in (F(0), F(1, 4), F(1, 2), F(1)):
            u = y-1
            values = [sum(coeff(j, k)*u**k for k in range(j+1))
                      for j in range(m+1)]
            basis = [sum(values[j]*coeff(j, k) for j in range(k, m+1))
                     for k in range(m+1)]
            # Squared norm, integral and evaluation on every basis monomial.
            assert sum(a*b*factorial(i+j) for i, a in enumerate(basis)
                       for j, b in enumerate(basis)) == sum(v*v for v in values)
            for power in range(m+1):
                assert sum(a*factorial(i+power) for i, a in enumerate(basis)) == u**power
                tests += 1
    return tests


def cancellation():
    # For every pair, x=e^{-hE/2}, d/h integer, and tau=h. Check both
    # signs of insertion and restoration of the tail in the unexpanded sum.
    cases = 0
    for n, x, d in product((2, 5, 11, 17), (F(9, 10), F(4, 5)), range(1, 11)):
        z, t, r = x*x, x, F(2)
        v = (1-z)/(t-z)*t**(-d-n)*direct(n, 2*r*z-1)/direct(n, 2*r*z/t-1)
        assert sum(c*z**j*((1-z)-(t-z)*t**(d+n-j)*v)
                   for j, c in enumerate(polynomial(n, r))) == 0
        cases += 1
    return cases


if __name__ == "__main__":
    print("Periodic forms including repeated commutators", transfer())
    print("Laguerre evaluation identities", laguerre())
    print("Exact cancellations with an energy difference", cancellation())
