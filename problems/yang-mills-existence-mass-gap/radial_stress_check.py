"""Finite tests for the radial-stress manuscript.  Only the standard library.

No construction, operator theorem, infinite schedule or limiting mass
bound is checked by these controls.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, sqrt, log, pi, asinh, isclose


def contractions():
    # Work before Wick factors diag(i,1,1,1) on external indices.
    # Contractions on internal indices carry the corresponding square.
    signs = (-1, 1, 1, 1)
    ct = [0, 0]
    for E in range(1, 7):
        for x in product(range(-3, 4), repeat=3):
            k2 = sum(p*p for p in x)
            sigma = E*E - k2
            if sigma < 0:
                continue
            v = (E,) + x
            ct[int(sigma == 0)] += 1

            def P(a, b):
                return v[a]*v[b] + (a == b)*sigma*signs[a]

            def st(a, b, c, d):
                return (3*(P(a, c)*P(b, d) + P(a, d)*P(b, c))
                        - 2*P(a, b)*P(c, d))

            def sc(a, b, c, d):
                return 2*P(a, b)*P(c, d)

            def traced(T, a, b):
                return sum(signs[j]*(3*T(a, j, b, j)-T(a, b, j, j))
                           for j in range(4))

            for a, b in product(range(4), repeat=2):
                assert traced(sc, a, b) == 0
                assert traced(st, a, b) == 30*sigma*P(a, b)
            # Sum transverse differences before division by three.
            raw = sum(traced(st, j, j) for j in range(1, 4))
            raw += 3*traced(st, 0, 0)
            assert raw == 30*sigma*(3*sigma+4*k2)
            assert st(0, 0, 0, 0) == 4*k2*k2
            assert sc(0, 0, 0, 0) == 2*k2*k2
            for t, target in ((st, 6*sigma*k2*k2), (sc, 0)):
                z = sum((k2*(i == j)-v[i]*v[j])*t(0, i, 0, j)
                        for i, j in product(range(1, 4), repeat=2))
                assert z == target
    assert min(ct) > 0
    return ct


def change_of_scale():
    # Raw relations in the compact spatial differences, including the
    # three-dimensional Fourier Jacobian and R^3 of the test.
    c = [Q(1), Q(-5, 4), Q(1, 4)]
    scales = [1, 2, 4]
    for j in range(3):
        h = Q(scales[j])
        assert c[j]*h**(-4)*h**(-3)*h**3*h**4 == c[j]
    assert sum(c) == sum(b*h*h for h, b in zip(scales, c)) == 0
    assert sum(b*h**4 for h, b in zip(scales, c)) == 45
    # If the normalized linear term is not cancelled the fixed positive
    # mass contribution grows with R instead of decaying.
    assert sum(b*h*h for h, b in zip([1, 2], [1, -1])) == -3
    count = 0
    for alpha in (Q(j, 100) for j in range(101)):
        x = 60-240*alpha+192*alpha**2
        y = 48*alpha**2-40*alpha
        if alpha >= Q(16, 17):
            assert x > 0 and y > 0
        if alpha == Q(9, 10):
            assert x < 0
        assert 2*(16*alpha**2-y) + 64*alpha**2-80*alpha == 0
        count += 1
    for d, z, p in product([0, .1, 1., 3.], [0, .1, 2., 20.],
                           [.1, .3, 1., 2.]):
        def val(k):
            w = sqrt(z+(p*k)**2)
            return exp(-d*w)/(2*w)
        assert val(1) > val(2)
        assert val(1) - 1.25*val(2) + .25*val(4) > 0
        count += 1
    return count


def simpson(f, lo, hi, intervals=4096):
    assert intervals % 2 == 0
    h = (hi-lo)/intervals
    z = sum((2+2*(j % 2))*f(lo+h*j) for j in range(1, intervals))
    return (f(lo)+z+f(hi))*h/3


def spectral():
    # Independent changes of variable for the two formulas for S.
    # Put z=r*sqrt(sigma), k*r=z*sinh(t), E*r=z*cosh(t) or
    # use the radial momentum p=r*k directly.
    count = 0
    for z in (.125, .35, 1., 2., 4., 8., 12.):
        def radial(p):
            E = sqrt(z*z+p*p)
            return exp(-E)*p*p/E*(z*z+4*p*p/3)
        def schwinger(u):
            return u*u*exp(-u-z*z/(4*u)) if u else 0
        p = simpson(radial, 0, 70, 16384)
        h = simpson(schwinger, 0, 70, 16384)
        assert isclose(p, 4*h, rel_tol=2e-7, abs_tol=1e-10)
        count += 1
    # Maxwell coefficient from the energy density at fixed E, without
    # the proper-time kernel.  z=sigma/E^2 and u=sqrt(1-z).
    coeff = (Q(4, 3)-1)*(Q(1, 5)-Q(1, 7))*2
    coeff += (Q(1, 3)-Q(1, 5))*2
    coeff *= Q(5, 12*80)*5040
    assert coeff == 8
    assert Q(5*16*24, 3*80) == coeff
    return count


def tallies():
    # Verify the fifth-power log schedule without exponentiating the
    # distances themselves.  log V = log K + (log X)/5.
    eta = .001
    for lX in range(4, 5001):
        stop = log(100)+lX/5
        x = log(12)
        n = 1
        while x < stop:
            y = log(eta)+5*x
            assert y > x+log(2)
            x = min(stop, y)
            n += 1
        assert n <= log(lX)/log(5)+5
    # Compare direct recurrence with a logarithmic upper envelope.
    for H in (8, 40, 120):
        base = log(4*H)
        for pieces in range(1, 6):
            x = base
            for _ in range(pieces):
                x = log(100+exp(-4*x))+5*x
            assert x <= 5**pieces*(base+log(101)/4)
    return 4997


if __name__ == "__main__":
    print("Projection checks, timelike and null:", contractions())
    print("Spatial and angular tests:", change_of_scale())
    print("Two spectral integrals, numerical cases:", spectral())
    print("Prescribed scales, log-coordinate cases:", tallies())
    print("Finite controls only. No inferred Yang-Mills gap.")
