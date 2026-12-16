#!/usr/bin/env python3
"""Run with python3 coherent_count_check.py. No external packages.

Rank estimates are exact. The Gaussian coefficient, SU(2) transport,
high-frequency shifts and U(1) transfer checks use floating point.
"""
from itertools import product
from math import comb, cos, exp, factorial, fsum, pi, sin, sqrt
from random import Random


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def rank_check():
    checked = 0
    for m in range(1, 61):
        for k in range(1, max(1, m//3)+1):
            for j in range(1, k+1):
                rank = sum(comb(m-j, i) for i in range(k-j+1))
                lhs = comb(m, j)*rank
                check(lhs <= 2*comb(m, k)*comb(k, j), "mean lift cost")
                checked += 1
    return checked


def falling(x, n):
    return factorial(x)//factorial(x-n) if x >= n else 0


def fock_check():
    # Direct Taylor coefficient norms versus the differentiated kernel.
    # The two polynomial factors are in disjoint coordinates.
    support = [(.3, -.2, .4), (-.6, .5, .25), (.2, .3, .67)]
    checked = 0
    for q, r, sigma in product((1, 2, 4), (1, 3), (.75, 1., 1.6)):
        coeff = {(0, 0): 1+2j, (q, 0): -.2j, (0, r): -.53, (q, r): .6+.7j}

        def derivative(x, y, a, b):
            return sum(c*falling(i, a)*falling(j, b)*x**(i-a)*y**(j-b)
                       for (i, j), c in coeff.items() if i >= a and j >= b)

        def coefficient(i, j):
            return sum(c*sigma**(-a-b) * sum(
                    weight*(sigma*x)**(i-a)*(sigma*y)**(j-b)
                    /factorial(i-a)/factorial(j-b) for x, y, weight in support)
                for (a, b), c in coeff.items() if i >= a and j >= b)

        direct = fsum(abs(coefficient(i, j))**2*factorial(i)*factorial(j)
                      for i, j in product(range(30), repeat=2))
        kernel = 0j
        for (x, y, u), (z, w, v) in product(support, repeat=2):
            cross = sum(derivative(x, y, a, b)*derivative(z, w, a, b).conjugate()
                        /factorial(a)/factorial(b)/sigma**(2*(a+b))
                        for a, b in product(range(q+1), range(r+1)))
            kernel += u*v*exp(sigma*sigma*(x*z+y*w))*cross
        check(abs(direct-kernel) <= 1e-11*(1+direct), "complex Gaussian expansion")
        checked += 1
    return checked


def multiply(a, b):
    w, x, y, z = a
    r, s, t, u = b
    return (w*r-x*s-y*t-z*u, w*s+x*r+y*u-z*t,
            w*t-x*u+y*r+z*s, w*u+x*t-y*s+z*r)


def inverse(a):
    return (a[0], -a[1], -a[2], -a[3])


def conjugate(a, b):
    return multiply(multiply(a, b), inverse(a))


def su2_check():
    rng = Random(403958)
    checked = 0
    for _ in range(240):
        def draw():
            a = [rng.gauss(0., 1.) for _ in range(4)]
            norm = sqrt(sum(s*s for s in a))
            return tuple(t/norm for t in a)

        def phase(t):
            return (cos(t), sin(t), 0., 0.)

        U, V, H, K, R = (draw() for _ in range(5))
        def wilson(u, v):
            return multiply(multiply(u, H), inverse(multiply(K, v)))

        for length in (1, 2, 8, 23):
            for index in range(length):
                a, b = 1-index/length, 1-(index+1)/length
                shift = rng.uniform(-1., 1.)
                x = conjugate(R, phase(shift*a))
                y = conjugate(inverse(K), conjugate(R, phase(shift*b)))
                direct = wilson(multiply(x, U), multiply(y, V))[0]
                pred = multiply(conjugate(R, phase(shift/length)), wilson(U, V))[0]
                check(abs(direct-pred) <= 2e-14, "SU(2) temporal cancellation")
                checked += 1
    return checked


def shift_check():
    # cos(t) is the normalized defining character of SU(2) on a torus.
    shifts = (0., pi/2, pi)
    checked = 0
    for q, i, j in product((1, 3, 17, 127), range(97), range(81)):
        angle, target = 2*pi*i/97, j/40-1
        sep = max(min(abs(cos(q*(angle+sign*x/q))-target)
                      for sign in (-1, 1)) for x in shifts)
        check(sep > .42, "two-sided torus displacement")
        checked += 1
    return checked


def abelian_check():
    # For spatial coupling zero, cos(q theta_p) is an exact eigenfunction
    # on an elementary U(1) plaquette. The normalized transfer eigenvalue
    # is the fourth power of the one-link Fourier coefficient.
    checked = 0
    for beta in (1., 4., 9., 16., 36., 64.):
        def bessel(q):
            term = (beta/2)**q/factorial(q)
            terms = [term]
            for j in range(1, 180):
                term *= (beta/2)**2/(j*(q+j))
                terms.append(term)
            return fsum(terms)
        weights = [exp(beta*(cos(2*pi*i/512)-1)) for i in range(512)]
        for q in range(1, int(sqrt(beta))+1):
            step = fsum(w*cos(2*pi*i*q/512)
                        for i, w in enumerate(weights))/fsum(weights)
            check(abs(step-bessel(q)/bessel(0)) < 1e-12, "U(1) Fourier coefficient")
            check(step**(-4) <= 1+32*q*q/beta, "sample plaquette cost")
            checked += 1
    return checked


if __name__ == "__main__":
    print("exact derivative rank checks", rank_check())
    print("Gaussian coefficient checks", fock_check())
    print("SU(2) temporal transport checks", su2_check())
    print("SU(2) two-sided shifts", shift_check())
    print("U(1) Wilson plaquette eigenvalues", abelian_check())

