#!/usr/bin/env python3
"""Finite controls for transverse-weight.tex, using only the standard library."""
from fractions import Fraction as Q
from itertools import product
from math import atan, cos, exp, pi, sin, sqrt


def powers():
    # Include small exponents as well as large, noninteger approximate charges.
    for d0, eps in product((Q(1, 10), Q(1), Q(17, 3), Q(99)), (Q(1, 3), Q(1, 200))):
        n = 0
        exponent = Q(0)
        while 2*d0*(1-exponent) >= eps/2:
            exponent = (1+3*exponent)/4
            n += 1
        assert exponent == 1-Q(3,4)**n
        assert 2*d0*exponent-eps/2 > 2*d0-eps
        for r in (Q(2),Q(8),Q(16)):
            # Filter comparison (2.2) on each atom, before the cutoff at one.
            R = 2*r
            for s in (Q(1,4096),Q(1,3),Q(2),Q(15)):
                # Test integer exponents here to keep the comparison exact.
                for N in (4,7,18):
                    lhs = r**6 / (1+r*r*s)**N
                    rhs = (R/r)**(2*N-6) * R**6 / (1+R*R*s)**N
                    assert lhs <= rhs
        print("d, eps, passes", d0, eps, n)


def moments():
    # Positive polynomial forms including covariance of the two factors.
    atoms = [(Q(i+1, 5), Q(1+i*i, 17), Q(i+2, 35)) for i in range(7)]
    assert sum(p for _,_,p in atoms) == 1
    for m in range(1,18):
        moment = lambda j: sum(y*x**j*p for x,y,p in atoms)
        assert moment(1)**m <= moment(0)**(m-1) * moment(m)
        assert moment(m)**2 <= sum(y*y*p for _,y,p in atoms)*sum(x**(2*m)*p for x,_,p in atoms)
    # Causal cluster powers, all positive compositions without singleton blocks.
    def visit(r, n, total):
        if n == 0:
            assert 2*r-total <= 0
            return
        for length in range(2,n+1):
            visit(r+1,n-length,total)
    for j in range(2,21):
        visit(0,j,j)


def geometric():
    for D in (1,5,900):
        c = (D+1)/(2*(sqrt(2)-1))
        assert abs(1-(4/pi)*atan((D+1)/(2*c))-.5) < 1e-14
        assert 4*c*c/(D+1) < 20*(D+2)
    checks = 0
    # Compute small light-ray momentum by rationalization to avoid cancellation.
    for R, d in product((128.,65536.,2.**30), (1/8,1/2,1.,5.,100.)):
        k = R*min(d,1.)
        for t, frac, ang in product((1.,1.2,2.), (0.,.1,1.), (-.1,0.,.1)):
            E, s = d*t, frac/R**2
            p = sqrt(E*E-s)
            a = ang/(d*R)
            minus = (s+(p*sin(a))**2)/(E+p*cos(a))
            Rp = .5*R*(k*minus+(E+p*cos(a))/k)
            assert .25 <= Rp <= 10*(1+d)
            checks += 1
    h = Q(1,37)
    for d in (h/2048, h/3, h, h*3, h*700):
        for E in (d,2*d):
            if d <= h:
                k=h/d
                for x in (Q(0), E/2,E):
                    eprime=(k*(E+x)+(E-x)/k)/2
                    assert h/2 <= eprime <= 2*h
            else:
                k=d/h
                umax=h*h/16
                assert (k*(umax+h*h/25)/d + 2*E/k)/2 <= 3*h
                assert E/(2*k) >= h/2
    print("harmonic interval, cap and reference boosts", checks)


if __name__ == "__main__":
    powers()
    moments()
    geometric()
    print("PASS: finite interpolation, moment, geometry and power checks.")
