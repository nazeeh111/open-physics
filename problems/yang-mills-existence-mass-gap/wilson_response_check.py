#!/usr/bin/env python3
"""Finite checks for Thermal eigenvalue response in weakly coupled lattice gauge theories.

Run python3 wilson_response_check.py. No external packages required. Integer
Gram determinants and thermal coefficients use exact arithmetic. The remaining
tests are double-precision comparisons, not simulations of gauge fields.
"""
from fractions import Fraction
from itertools import product
from math import (asinh, cos, cosh, exp, expm1, fsum, isclose, log, pi, prod,
                  sin, sqrt, tanh)
from random import Random


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def close(a, b, name, tol=5e-10):
    require(isclose(a, b, rel_tol=tol, abs_tol=tol), f"{name} {a} != {b}")


def determinant(matrix):
    """Bareiss elimination on the positive definite matrices below."""
    a = [row[:] for row in matrix]
    old = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        require(pivot > 0, "positive pivot")
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                z = a[i][j]*pivot-a[i][k]*a[k][j]
                a[i][j], residue = divmod(z,old)
                require(residue == 0, "Bareiss divisibility")
        old = pivot
    return a[-1][-1]


def zero_matrix(n):
    return [[0]*n for _ in range(n)]


def add_square(matrix, cochain, weight=1):
    for i,u in cochain.items():
        for j,v in cochain.items():
            matrix[i][j] += weight*u*v


def geometry(lengths, temporal, spatial):
    """Check the two lattice covolumes by incidence, without Fourier analysis."""
    sites = list(product(*(range(s) for s in lengths)))
    address = {p:j for j,p in enumerate(sites)}
    volume = len(sites)
    links = 4*volume
    grads = [{} for _ in sites]
    seams = [{} for _ in lengths]
    scalar, anis = zero_matrix(volume), zero_matrix(volume)
    gram = zero_matrix(links)

    def shifted(p,mu):
        q = list(p)
        q[mu] = (q[mu]+1) % lengths[mu]
        return tuple(q)

    def edge(p,mu):
        return 4*address[p]+mu

    for p in sites:
        for mu in range(4):
            e, q = edge(p,mu), shifted(p,mu)
            if p[mu]+1 == lengths[mu]:
                seams[mu][e] = 1
            grads[address[p]][e] = -1
            grads[address[q]][e] = 1
            diff = {address[p]:-1, address[q]:1}
            add_square(scalar,diff)
            add_square(anis,diff,temporal if mu == 0 else spatial)
            for nu in range(mu+1,4):
                face = {e:1, edge(q,nu):1, edge(shifted(p,nu),mu):-1,
                        edge(p,nu):-1}
                add_square(gram,face,temporal if mu == 0 else spatial)
    for g in grads:
        add_square(gram,g,temporal)
    for mu in range(4):
        add_square(gram,{edge(p,mu):1 for p in sites},temporal)
    basis = grads[1:]+seams
    closed_gram = [[sum(a*b.get(i,0) for i,a in g.items()) for b in basis]
                   for g in basis]
    det = volume*determinant([row[1:] for row in scalar[1:]])
    det_x = volume*determinant([row[1:] for row in anis[1:]])
    require(determinant(closed_gram) == volume*det, "closed link lattice")
    # The harmonic regularizer has eigenvalue temporal*volume, four times.
    expected = (temporal*volume)**4*temporal**(2*(volume-1))*(det*det_x)**2
    require(determinant(gram) == expected, "weighted curl Gram determinant")


def fourier():
    cases = 0
    for r,x,sigma in product(range(3,19),[.0625,.4,.75,1.],[.25,.61,1.7,3.2]):
        energy = 2*asinh(sqrt(x)*sigma/2)
        slope = tanh(energy/2)/x
        occ = 1/expm1(r*energy)
        d = [4*sin(pi*k/r)**2 + x*sigma**2 for k in range(r)]
        close(prod(d),exp(r*energy)*(1-exp(-r*energy))**2, "temporal factor")
        close(prod(4*sin(pi*k/r)**2 for k in range(1,r)),r*r,"zero mode")
        for j in range(r):
            actual = sigma**2*fsum(cos(2*pi*k*j/r)/d[k] for k in range(r))/r
            theory = 2*slope*sqrt(occ*(1+occ))*cosh((r/2-j)*energy)
            close(actual,theory,"lag kernel")
            cases += 1
    return cases


def tilt():
    # A uniform point of S^3 has polar density 2 sin^2(theta)/pi.
    n = 1024
    for x in [.01,.05,.125,.25,.5,.75,1.]:
        a = [sin((j+.5)*pi/n)**2 for j in range(n)]
        g = [1-(1-x)*v for v in a]
        value = 2*fsum(v/w**2 for v,w in zip(a,g))/n
        num = 4*fsum(v*v/w**3 for v,w in zip(a,g))/n
        num2 = 12*fsum(v**3/w**4 for v,w in zip(a,g))/n
        close(value,x**(-1.5),"singular mode normalization")
        close(num/value,1.5/x,"singular mode mean")
        close(num2/value-(num/value)**2,1.5/x**2,"singular mode variance")


def spectral():
    """Include repeated eigenvalues in mixed bases. The atom includes full blocks."""
    rng = Random(95712532)
    cases = 0
    for n in [3, 7, 12]:
        for _ in range(10):
            lam = [1.,1.]+[rng.uniform(.7,.97) for i in range(n-2)]
            entries = [[rng.uniform(-2,2) for _ in lam] for _ in lam]
            mat = [[(entries[i][j]+entries[j][i])/2 for j in range(n)]
                   for i in range(n)]
            for r in [4,10,16,22]:
                powers = [fsum(v**k for v in lam) for k in range(r+3)]
                mean = [fsum(v**k*mat[i][i] for i,v in enumerate(lam))/powers[k]
                        for k in [r,r+1]]
                amplitudes = {}
                for i,a in enumerate(lam):
                    for j,b in enumerate(lam):
                        c = (mat[i][j]-(mean[0] if i==j else 0))**2
                        amplitudes[i,j] = (a*b)**(r/2)*c/powers[r]
                diagonal = fsum(c for (i,j),c in amplitudes.items() if lam[i]==lam[j])
                midpoint = fsum(amplitudes.values())
                chisq = powers[r]*powers[r+2]/powers[r+1]**2-1
                lower = (mean[1]-mean[0])**2/chisq
                require(lower <= diagonal+1.e-12 and diagonal <= midpoint,
                        "integer lower and upper bounds")
                for lag in range(1,r):
                    trace = fsum(a**lag*b**(r-lag)*mat[i][j]**2
                                 for i,a in enumerate(lam)
                                 for j,b in enumerate(lam))/powers[r]-mean[0]**2
                    mgf = fsum(c*exp((r/2-lag)*(log(lam[j])-log(lam[i])))
                               for (i,j),c in amplitudes.items())
                    close(trace,mgf,"midpoint Laplace law")
                    cases += 1
    return cases


def coefficients():
    # Coefficients for a single color after removing the common pi^2.
    b = Fraction(4,15)
    period = Fraction(2**3-1,2*3)
    require((b/2)*period*Fraction(4,3)**2 == Fraction(112,405),
            "squared length factor")
    slope = b*(1-Fraction(1,2)**4)/4
    require(slope == Fraction(1,16), "logarithmic coupling derivative")
    require(slope*Fraction(2,3) == Fraction(1,24), "purity difference")
    # Independent integration by composite Simpson on [0,48].
    n = 4096
    y = [48*i/n for i in range(n+1)]
    vals = [0.]+[u**4*exp(u)/expm1(u)**2 for u in y[1:]]
    total = 16/n*fsum(v*(1 if i in (0,n) else 2 if i%2==0 else 4)
                      for i,v in enumerate(vals))
    close(total,4*pi**4/15,"radial integral")


if __name__ == "__main__":
    geometry((2,2,2,2),2,1)
    geometry((3,2,2,2),5,3)
    print("exact lattice determinant identities",4)
    print("finite Fourier comparisons",fourier())
    tilt()
    print("singular mode comparisons",21)
    print("energy-difference comparisons",spectral())
    coefficients()
    print("all coefficient and finite checks passed")
