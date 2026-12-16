"""Finite checks of heat bridge comparisons.

At zero frequency, all arithmetic for matrix interpolation and the
pressure test uses rationals. Simpson quadrature is exact on the
cubics in that calculation. The nonzero-frequency controls integrate
the individual terms numerically, including mixtures of distinct levels.
"""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import sin


def check_path(first, second, k, cm, theta=None):
    a, b = first, second
    c, d = cm
    diag = (a, b)
    x, y = 1-a*a, 1-b*b
    assert k*k < x*y
    exact = theta is None
    z = 1 if exact else exp(1j*theta)
    sinc = 1 if exact else sin(theta)/theta
    weights = [sinc*t/(1-z*t) for t in diag]
    osc = [t if exact else z.conjugate()*t*(1-z*t)/(1-z.conjugate()*t)
           for t in diag]
    target = sum(sinc*t*(1-t*t)/(1-2*z.real*t+t*t)*v*v for t, v in zip(diag, cm))

    def values(t, ell):
        phase = 1 if exact else exp(2j*theta*t)
        shift = t if exact else (phase-1)/(2j*theta)
        w, v = ((phase*l+shift)*r for l, r in zip(weights, cm))
        # B_t = I-t(I-Lambda^2)+t(1-t)ell S, S interchanges the slots.
        e = ell*t*(1-t)
        mixed = c*((1-t*x+osc[0])*w+e*v)+d*(e*w+(1-t*y+osc[1])*v)
        energy = (x*w.conjugate()*w+y*v.conjugate()*v
                  -2*ell*(1-2*t)*(w.conjugate()*v).real)
        assert energy.real >= 0
        return 2*mixed.real, energy.real

    def quad(ell):
        count = 2 if exact else 96
        mixed, energy = 0, 0
        for j in range(count+1):
            weight = 1 if j in (0, count) else 4 if j % 2 else 2
            pair = values(Q(j, count) if exact else j/count, ell)
            mixed += weight*pair[0]
            energy += weight*pair[1]
        return mixed/(3*count), energy/(3*count)

    m, e = quad(k)
    if exact:
        assert m-e == target
        _, original = quad(0)
        assert m-original != target
        assert (m-e+e)**2 >= 4*target*e
    else:
        assert abs(m-e-target) < 3e-6
    return e


def pressure_cases():
    count = 0
    for numerator, increment in product(range(31), range(31)):
        F, D = Q(numerator, 17), Q(increment, 11)
        if F*F <= D*(F+2*D):
            assert 3*F <= 2*(F+D)
            count += 1
    assert Q(2, 3) < Q(7, 8)**3
    # Sharpness of the two-thirds consequence at coefficient one.
    assert Q(2)**2 == 1*(Q(2)+2)
    return count


if __name__ == "__main__":
    exact = numerical = 0
    for a, b, k, c, d in product((Q(1, 4), Q(2, 5), Q(3, 5)),
                                 (Q(2, 3), Q(3, 4), Q(9, 10)),
                                 (Q(-1, 8), Q(1, 7)), (-2, 1, 3), (-3, 2)):
        check_path(a, b, k, (c, d))
        exact += 1
        for theta in (-2.2, -.4, .7, 2.4):
            check_path(float(a), float(b), float(k), (c, d), theta)
            numerical += 1
    print(exact, "rational matrix controls and failed diagonal replacements,",
          numerical, "oscillatory controls,", pressure_cases(), "pressure comparisons")
