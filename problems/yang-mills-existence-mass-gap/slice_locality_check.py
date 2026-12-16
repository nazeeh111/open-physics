#!/usr/bin/env python3
"""Finite consistency tests for slice-locality.tex, standard Python only.

All assertions concern the listed finite examples or elementary expressions.
No infinite-volume, regularity or endpoint theorem is inferred by sampling.
"""
from cmath import exp as cexp
from fractions import Fraction
from itertools import product
from math import (acosh, cos, cosh, exp, floor, lgamma, log, pi, sin, sinh, sqrt)
from random import Random


def shifted(x, i, s, side):
    y = list(x)
    y[i] = (x[i]+s)%side[i]
    return tuple(y)


def torus_kernel(side, phase, t):
    """Truncated path sum of exp(−tH) acting on delta at the origin."""
    d = len(side)
    sites = list(product(*(range(k) for k in side)))
    value = dict.fromkeys(sites, 0j)
    term = value.copy()
    term[(0,)*d] = exp(-2*d*t)
    for order in range(81):
        nxt = dict.fromkeys(sites, 0j)
        for x in sites:
            value[x] += term[x]
            for i in range(d):
                y = shifted(x, i, 1, side)
                edge = phase[x, i]*t/(order+1)
                nxt[x] += edge*term[y]
                nxt[y] += edge.conjugate()*term[x]
        term = nxt
    assert sum(abs(x) for x in term.values()) < 1e-45
    return value


def gauge_comparison():
    side = (4, 5, 6)
    sites = tuple(product(*(range(k) for k in side)))
    r = Random(230916)
    phases = {(x, i):cexp(2j*pi*r.random()) for x in sites for i in range(3)}
    local = {x:cexp(2j*pi*r.random()) for x in sites}
    gauge = {(x,i):local[x]*v*local[shifted(x,i,1,side)].conjugate()
             for (x,i),v in phases.items()}
    flat = dict.fromkeys(phases, 1.+0j)
    for t in (1e-6, .2, 1):
        a = torus_kernel(side, phases, t)
        b = torus_kernel(side, flat, t)
        c = torus_kernel(side, gauge, t)
        assert abs(sum(b.values())-1) < 1e-13
        for x in sites:
            assert abs(a[x]) <= b[x].real + 2e-15
            assert abs(c[x]-local[x]*a[x]*local[(0,0,0)].conjugate()) < 2e-14
            distance = sum(min(z,n-z) for z,n in zip(x,side))
            if distance:
                rate = acosh(sqrt(1+(distance/(6*t))**2))
                assert abs(a[x]) <= exp(6*t*(cosh(rate)-1)-distance*rate)+1e-14
        if t < 1e-5:
            assert abs(b[1,0,0].real/t-1) < 7e-6
    print("Gauge changes, path domination and short-time orientation passed on 4×5×6.")


def difference(t,m,kappa=0):
    """Difference of independent Poisson laws via a finite window at its mode."""
    a = t*exp(kappa)
    b = t*exp(-kappa)
    mode = .5*(sqrt(m*m+4*a*b)-m)
    window = int(90+14*sqrt(mode+1))
    return sum(exp(-a-b+(m+l)*log(a)+l*log(b)-lgamma(m+l+1)-lgamma(l+1))
               for l in range(max(0,int(mode)-window),int(mode)+window+1))


def tilt():
    for kappa in (.2,.5,1.0):
        for t in (1.,3.,8.,16.,32.):
            for m in (0,1,4,16,50):
                p = difference(t,m)
                q = difference(t,m,kappa)
                assert abs(exp(kappa*m-2*t*(cosh(kappa)-1))*p/q-1) < 2e-12
        for j in (2,4,8,16,32):
            v = 2*sinh(kappa)
            m = floor(v*j*j)
            for t in (j*j,j*j+j,(j+1)**2-1.e-8):
                q = difference(t,m,kappa)
                assert .0001 < sqrt(t)*q < .42
    for j in range(1,500):
        critical = Fraction((j+1)**4-j**4, 2*j**3)
        beyond = Fraction((j+1)**6-j**6, 3*j**3)
        assert 2 < critical <= Fraction(15,2)
        assert beyond >= 2*j*j
    print("75 tilted Poisson comparisons, 45 local windows and 499 rational endpoint tests passed.")


def continuum():
    for t in (.25,1.,2.):
        expected = (4*pi*t)**(-1.5)*exp(-3/(4*t))
        errors = []
        for n in (4,8,16,32):
            actual = (n*difference(t*n*n,n))**3
            errors.append(abs(actual/expected-1))
        assert all(e1>e2 for e1,e2 in zip(errors,errors[1:]))
        assert errors[-1] < .002
    for lam in (.5,1,3,12):
        # The endpoint approached from below as the physical mesh decreases.
        rates = [n*acosh(1+lam/(6*n*n)) for n in (1,2,4,8,16)]
        assert all(x<y for x,y in zip(rates,rates[1:]))
        assert rates[-1] < sqrt(lam/3)
    print("Diffusive normalization and graph-to-physical rates passed.")


def plateau_and_resolvent():
    # Nearest-neighbor resolvent in three dimensions by finite Fourier transform.
    modes = list(product(range(6),repeat=3))
    spec = [round(sum(4*sin(pi*k/6)**2 for k in z)) for z in modes]
    assert {0,1,4}.issubset(set(spec))
    for delta in (100.,1000.,1e4):
        kernel = sum(cos(2*pi*z[0]/6)/(delta+s)
                     for z,s in zip(modes,spec))/216
        assert abs(delta**2*kernel-1) < 13/delta
    for normalize in (True,False):
        lo, hi = 0.,1.
        for _ in range(80):
            e = (lo+hi)/2
            A = 1. if normalize else 1+e
            if (1-e)**4 > A**3*e:
                lo = e
            else:
                hi = e
        e = (lo+hi)/2
        A = 1. if normalize else 1+e
        t = log(A/(1-e))
        assert abs(A*exp(-t)-1+e)<1e-14
        assert abs(A*exp(-4*t)-e)<1e-14
        print("Minimum plateau error, normalized =",normalize,":",format(e,".12f"))
    print("Side-six resolvent and plateau values passed.")


if __name__ == "__main__":
    gauge_comparison()
    tilt()
    continuum()
    plateau_and_resolvent()
