#!/usr/bin/env python3
"""Checks for Positive light ray integrals and negative spacetime averages.

Python 3, standard library.  The polynomial disk laws below have finite
smoothness. They give analytic controls for the inversion and quadrature,
not replacements for the smooth compact profiles used in the proof.
"""
from math import sqrt, fsum, sin, cos, pi, gamma, exp, isclose


def legendre(n):
    def val(z):
        r, s = 1., z
        for j in range(2, n+1):
            r, s = s, ((2*j-1)*z*s-(j-1)*r)/j
        return s, n*(r-z*s)/(1-z*z)
    for j in range(n):
        x = cos(pi*(j+.75)/(n+.5))
        for _ in range(24):
            p, dp = val(x)
            x -= p/dp
            if abs(p/dp) < 1.e-16:
                break
        yield x, 2./((1-x*x)*val(x)[1]**2)


GAUSS = tuple(legendre(72))


def integral(f, a, b):
    h, x0 = (b-a)/2, (b+a)/2
    return h*fsum(w*f(x0+h*x) for x, w in GAUSS)


def profile(p):
    radius, speed = sqrt(p+2), sqrt((p+2)/(p+3))
    c = (p+1)/(pi*radius)*sqrt(pi)*gamma(p+1)/gamma(p+1.5)

    def ell(b):
        return (p+1)/(pi*radius**2)*max(0., 1-(b/radius)**2)**p

    def f(r):
        if r >= speed:
            return 0.
        F = 2*c/3*(1-(r/speed)**2)**(p+.5)/(1-r*r)**(p+3)
        return F/pi*((p+.5)/(speed**2-r*r)-(p+3)/(1-r*r))

    def pressure(r):
        h = lambda w: w*w*(1-w*w)*f(w)
        if r > .8*speed:
            return -integral(h, r, speed)/r**3
        return integral(lambda w: w*w*(1-(r*w)**2)*f(r*w), 0, 1)

    def ray(b):
        # Original line with u=1.  Set s=1/t and v=(s*b,0,1-s).
        c = 1+b*b
        d2 = 1-c*(1-speed**2)
        if d2 <= 0:
            return 0.
        d = sqrt(d2)

        def integrand(theta):
            s = (1+d*sin(theta))/c
            ds = d*cos(theta)/c
            transverse, longitudinal = b*s, 1-s
            r = sqrt(transverse**2+longitudinal**2)
            D, H00 = pressure(r), f(r)
            P = ((1-r*r)*H00-D)/2
            H33 = longitudinal**2*H00+P+(D-P)*(longitudinal/r)**2
            H03 = longitudinal*H00
            return s*ds*(H00-2*H03+H33)

        return integral(integrand, -pi/2, pi/2)

    assert f(0.) < 0 < f(.98*speed)
    assert speed > 1/sqrt(2)
    for k in [2, 4]:
        moment = 4*pi*integral(lambda v: v**k*f(v), 0, speed)
        assert abs(moment-1) < 1.e-9, (p, k, moment)
    for k in [1, 3]:
        assert abs(2*pi*integral(lambda b: b**k*ell(b), 0, radius)-1) < 1.e-12
    errors = [abs(ray(b)-ell(b)) for b in (radius*j/30 for j in range(34))]
    assert max(errors) < 3.e-9, (p, max(errors))
    print("p=%d  34 direct ray integrals, maximum error %.3g" % (p, max(errors)))


def heat():
    # Subordination by direct integration in log s, h>0 and m>0.
    errors = []
    for h in [.3, 1, 4, 12]:
        for m in [.17, .7, 1.5]:
            for k in [0., .4, 1.25]:
                a = sqrt(m*m+k*k)

                def g(u):
                    s = exp(u)*h/a
                    return h/sqrt(pi*s)*exp(-h*h/s-a*a*s+2*h*a)

                errors.append(abs(fsum(integral(g, j, j+1)
                                       for j in range(-14, 14))-1))
                for v in [-.99, -.7, .3, .95]:
                    assert min(a+v*k/2, a-v*k/2) > k/2
    assert max(errors) < 2.e-12
    print("36 subordination ratios and 144 endpoint pairs, max error %.3g" %
          max(errors))


def virial():
    def rho(x):
        return max(0., 1-(8*x)**2)**4

    z = integral(rho, -.125, .125)
    for b in [12, 40, 200]:
        for initial in [.5, 100., 1.e5]:
            def g(t):
                def moment(s):
                    return initial+s*s
                return rho(t)*(moment(t)+(b-1)**2
                               -(moment(t+b)+moment(t-b))/2)
            value = integral(g, -.125, .125)/z
            assert isclose(value, 1-2*b, abs_tol=1.e-9)
    print("9 signed virial averages, initial moments from .5 to 100000")


if __name__ == "__main__":
    for degree in [6, 9, 12]:
        profile(degree)
    heat()
    virial()
