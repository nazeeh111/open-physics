#!/usr/bin/env python3
"""Finite tests for Thermal transfers from four scalar sites.

Uses only the standard library. These checks compare two representations
of a Gaussian torus and numerical asymptotics, including negative controls.
None of the tests certifies the continuum or infinite-period limits.
"""

from itertools import combinations_with_replacement, product
from math import (asin, asinh, ceil, cos, exp, expm1, fsum, isclose,
                  isqrt, log, pi, sin, sinh, sqrt, tanh)


def close(x, y, rel=2e-10, absolute=2e-13):
    assert isclose(x, y, rel_tol=rel, abs_tol=absolute), (x, y, x-y)


def integrate(f, a, b, n=256):
    assert n % 2 == 0
    h = (b-a)/n
    return h/3 * (f(a)+f(b)+fsum((4 if i % 2 else 2)*f(a+i*h)
                                  for i in range(1, n)))


def energy(h, mass, momentum):
    k2 = sum((2*sin(h*p/2)/h)**2 for p in momentum)
    return 2*asinh(h*sqrt(mass*mass+k2)/2)/h


def fourier_torus(n, h, mass, lag):
    """Direct 4D inverse of the nearest-neighbor operator on an axis."""
    v = 0.
    block = [[0.]*4 for _ in range(n)]
    scale = (n*h)**-4
    u = [2*pi*j/n for j in range(n)]
    lap = [(2*sin(z/2)/h)**2 for z in u]
    grad = [sin(z)/h for z in u]
    for a, b, c, d in product(range(n), repeat=4):
        den = mass*mass+lap[a]+lap[b]+lap[c]+lap[d]
        if not den:
            continue  # remove just the constant spacetime mode
        weight = scale/den
        v += weight * grad[a]**2
        for x in range(n):
            z = weight * cos(lag*u[a]+x*u[b])
            block[x][0] -= z * grad[a]**2
            block[x][1] -= z * grad[a]*grad[b]
            block[x][2] += z * grad[a]*grad[b]
            block[x][3] += z * grad[b]**2
    return v, block


def arcs(n, h, mass, lag):
    """Lists of (time symbol, space symbol, weight) by signed first mode."""
    p = n*h
    terms = [[] for _ in range(n)]
    # The two transverse indices enter through a sum of two squares.
    counts = {}
    for i, j in product(range(n), repeat=2):
        pair = tuple(sorted((min(i, n-i), min(j, n-j))))
        counts[pair] = 1+counts.get(pair, 0)
    for first, transverse in product(range(n), counts):
        index = (first, *transverse)
        k = [2*pi*j/p for j in index]
        e = energy(h, mass, k)
        if e == 0:
            terms[0].append((1., 0., p**-4))
            continue
        a, d = sinh(h*e)/h, sin(h*k[0])/h
        for sign, length in ((1, lag*h), (-1, p-lag*h)):
            w = counts[transverse]*exp(-length*e)/(2*a*p**3*(-expm1(-p*e)))
            terms[(sign*index[0]) % n].append((a, d, w))
    return terms


def price_sign(block):
    """Independent four-sign integral by differentiating a Gaussian density.

    Scale the 2 by 2 cross block by s in [0,1]. Differentiating in a
    correlation is a mixed density derivative. Integrating by parts in
    both coordinates sets their values to zero, with factor 4. The two
    remaining signs have the arcsine expectation at the conditional
    correlation from the Schur complement.
    """
    def derivative(s):
        total = 0.
        for i, row in enumerate(block):
            r, a, b, d = (s*block[i ^ offset] for offset in (0, 1, 2, 3))
            rho = (d*(1-r*r)+r*a*b)/sqrt((1-r*r-a*a)*(1-r*r-b*b))
            total += row*asin(rho)/sqrt(1-r*r)
        return total*(2/pi)**2
    return integrate(derivative, 0., 1., 32)


def offset_test(mass):
    # This small torus tests the separated-time identities at lag > 2h.
    # The growing polynomial sequence is a separate limit.
    n, h, lag = 10, .2, 4
    v, fields = fourier_torus(n, h, mass, lag)
    terms = arcs(n, h, mass, lag)
    wick = []
    direct = []
    signs = []
    for x, block in enumerate(fields):
        ta = tb = tc = 0.
        for j, modes in enumerate(terms):
            phase = 2*pi*j*x/n
            ta += cos(phase)*fsum(w*a*a for a, d, w in modes)
            tb += sin(phase)*fsum(w*a*d for a, d, w in modes)
            tc += cos(phase)*fsum(w*d*d for a, d, w in modes)
        for actual, reference in zip((ta, tb, -tb, tc), block):
            close(actual, reference, absolute=4e-12)
        g00, g01, g10, g11 = block
        direct.append(g00*g11)
        wick.append(g00*g11+g01*g10)
        sign = price_sign([y/v for y in block])
        signs.append(sign)
        if x == 0:
            close(sign, (2/pi)**2*asin(g00/v)*asin(g11/v), absolute=2e-16)
        # Hermite degree four and higher are bounded by ||G/v||^4.
        err = abs(sign-(2/(pi*v))**2*wick[-1])
        assert err <= (sum(y*y for y in block)/v**2)**2 + 3e-17
    assert abs(wick[1]-direct[1]) > .01*abs(direct[1])
    for mode in (0, 1, 3):
        def project(values):
            return fsum(y*cos(2*pi*mode*x/n) for x, y in enumerate(values))/n
        # Direct positive joint weight, including addition modulo n.
        pair = fsum(.5*w*v0*(a*e+b*d)**2
                    for j, row in enumerate(terms)
                    for a, d, w in row
                    for b, e, v0 in terms[(mode-j) % n])
        close(pair, project(wick), absolute=1e-12)
        assert project(signs) > 0 and pair > 0
        if mode == 0:
            assert abs(project(direct)-pair) > .01*pair
    print(f"torus m={mass:g}  h^4*v={h**4*v:.9f}  sign(x=h)={signs[1]:.8g}"
          f"  Wick ratio with/without mixed={wick[1]/direct[1]:.7f}")


def bump(u, g):
    return exp(-g*g/(u*(g-u))) if 0 < u < g else 0.


def quadratic_filter(h, g, rho):
    """Integrate the actual n=2 polynomial coefficients in the paper."""
    cutoff = rho*log(3)/pi
    def kernel(v, j):
        re = integrate(lambda u: bump(u, g)*cos(v*u), 0, g, 128)
        neg_im = integrate(lambda u: bump(u, g)*sin(v*u), 0, g, 128)
        c = 4*rho/(pi*h)*tanh(pi*v/(4*rho))
        return (re+c*neg_im-.5*c*c*re, -c*neg_im+c*c*re, -.5*c*c*re)[j]
    return [integrate(lambda v: kernel(v, j), 0, cutoff, 32)/pi
            for j in range(3)]


def finite_lags(n, h, mass, t, coeffs=None):
    """Full torus and positive-arc part on center line, all sign degrees."""
    p = n*h
    lags = [2*t+h*j for j in range(5 if coeffs else 1)]
    assert p > 4*t and 2*h < lags[0] and lags[-1] < p-2*h
    matrix = [[[0., 0.] for _ in lags] for _ in range(2)]
    # Reflect all three axes and sum over orbits to speed up the 3D sum.
    bins = [(2*pi*j/p, 1 if j == 0 or 2*j == n else 2)
            for j in range(n//2+1)]
    variance = 0.
    for triple in combinations_with_replacement(bins, 3):
        (x, ix), (y, iy), (z, iz) = triple
        e = energy(h, mass, (x, y, z))
        a = sinh(h*e)/h
        permutations = (0, 1, 3, 6)[len(set(triple))]
        d2 = sum(sin(h*r)**2 for r in (x, y, z))/(3*h*h)
        w = permutations*ix*iy*iz/(2*p**3*a*(-expm1(-p*e)))
        variance += d2*w*(1+exp(-p*e))
        for j, tau in enumerate(lags):
            for row, length in zip(matrix, (tau, p-tau)):
                weight = w*exp(-length*e)
                row[j][0] += weight*a*a
                row[j][1] += weight*d2
    def sign(pair):
        return (2/pi)**2*asin(pair[0]/variance)*asin(pair[1]/variance)
    plus = [sign(pair) for pair in matrix[0]]
    total = [sign([x+y for x, y in zip(pos, neg)])
             for pos, neg in zip(*matrix)]
    def read(values):
        return fsum(c*d*values[i+j] for i, c in enumerate(coeffs)
                    for j, d in enumerate(coeffs))/total[0]
    if coeffs:
        return read(total), read(plus)
    return h**4*variance, total[0]/h**8


def order_test():
    # Five genuine sign lags. The n=2 formula is used as an exact finite
    # reading here, with no assumption of small approximation error.
    h, g, rho, t, m = .1, 1.6, .1, 1., 1.
    coeffs = quadratic_filter(h, g, rho)
    assert g < 2*energy(h, m, (0.,))
    ratios = [finite_lags(n, h, m, t, coeffs) for n in (44, 62, 88)]
    assert all(0 < vacuum < total for total, vacuum in ratios)
    assert ratios[0][1] / ratios[0][0] < .95
    assert ratios[-1][1] / ratios[-1][0] > .999
    print("five-lag positive-arc share", *(round(y/x, 7) for x, y in ratios),
          f"  last normalized reading={ratios[-1][0]:.9g}")


def shells(bound):
    """All multiplicities for |n|^2 up to the given bound in Z^3."""
    counts = [0]*(bound+1)
    for i in range(isqrt(bound)+1):
        wi = 1 if i == 0 else 2
        for j in range(isqrt(bound-i*i)+1):
            base = i*i+j*j
            wij = wi*(1 if j == 0 else 2)
            counts[base] += wij
            for k in range(1, isqrt(bound-base)+1):
                counts[base+k*k] += 2*wij
    return counts


def fixed_period_test():
    """Compare h^-8 B with the continuum stress pair at the same period."""
    p, m, t = 4.4, 1., 1.
    # Integrate out the differentiated angle in c0 analytically. For
    # A equal to the other three lattice eigenvalues, the integral of
    # sin^2(u)/(A+2-2*cos(u)) is 1/(A+2+sqrt(A*(A+4))).
    def constant(n):
        vals = [4*sin(pi*(i+.5)/n)**2 for i in range(n//2)]
        return fsum(1/(a+2+sqrt(a*(a+4)))
                    for a in map(sum, product(vals, repeat=3)))*(2/n)**3
    c0 = constant(96)
    close(c0, constant(48), rel=5e-6)
    a = d = 0.
    for j, count in enumerate(shells(24**2)):
        k2 = (2*pi/p)**2*j
        e = sqrt(k2+m*m)
        weight = (exp(-2*t*e)+exp(-(p-2*t)*e))/(-expm1(-p*e))
        a += count*weight*e/(2*p**3)
        d += count*weight*k2/(6*e*p**3)
    target = (2/(pi*c0))**2*a*d
    ratios = []
    for n in (44, 88, 132):
        v, scaled = finite_lags(n, p/n, m, t)
        assert abs(v/c0-1) < .01
        ratios.append(scaled/target)
    assert all(x > y > 1 for x, y in zip(ratios, ratios[1:]))
    assert abs(ratios[-1]-1) < .01
    print(f"fixed period c0={c0:.9f}  h^-8 B / limit",
          *(round(y, 7) for y in ratios))


def scaled_sum(p, m, g, t, cost):
    """Exact continuum spatial grid. Truncate only PE_in-Pm > cost.

    For the energy test cubic symmetry kills the mixed term and gives
    mean square first component |k|^2/3 on each shell.
    """
    step = 2*pi/p
    last = ceil(((m+cost/p+g)**2-m*m)/step**2)
    table = []
    for j, count in enumerate(shells(last)):
        if count:
            r2 = step**2*j
            e = sqrt(m*m+r2)
            table.append((r2, e, count/(-expm1(-p*e))))
    values = [0., 0.]
    for k2, ek, nk in table:
        if p*(ek-m) > cost:
            break
        left = nk*exp(-p*(ek-m))
        for q2, eq, nq in table:
            u = eq-ek
            if u <= 0:
                continue
            if u >= g:
                break
            weight = left*nq*exp(-2*t*u-2*g*g/(u*(g-u)))/12
            values[0] += weight*ek*q2/eq
            values[1] += weight*eq*k2/ek
    return [a/p**4.5 for a in values]


def coefficient_test():
    m, g, t = 1., 1.5, .7
    # Independent radial integral, changing variable from |q| to E_q-m.
    def coefficient(n):
        integral = integrate(lambda u: (u*(u+2*m))**1.5*exp(-2*t*u)
                             * bump(u, g)**2, 0., g, n)
        return (m/(2*pi))**1.5*m/(24*pi*pi)*integral
    limit = coefficient(1024)
    close(limit, coefficient(512), rel=5e-13, absolute=0.)
    ratios, spatial = [], []
    for p in (24, 48, 96, 192):
        first, second = scaled_sum(p, m, g, t, 30.)
        ratios.append((first+second)/limit)
        spatial.append(p*second/limit)
    close(sum(scaled_sum(96, m, g, t, 36.))/limit, ratios[-2], rel=3e-9)
    assert all(x > y > 1. for x, y in zip(ratios, ratios[1:]))
    assert abs(2*ratios[-1]-ratios[-2]-1) < .004
    assert abs(spatial[-1]/spatial[-2]-1) < .05
    print(f"raw coefficient / kappa={limit:.11g}  scaled grid / limit",
          *(round(y, 7) for y in ratios))
    print("suppressed spatial term times P", *(round(y, 6) for y in spatial))


def spacelike_cost_test():
    for m, length, u in product((0., .3, 1.1), (.75, 1.2), (.5, 1., 10.)):
        r = sqrt(length*length+u*u)
        low = (r*sqrt(1+4*m*m/length**2)-u)/2
        assert low >= m-1e-14
        for transverse in (0., .12, 1.7):
            rest_energy = sqrt(m*m+length*length/4+transverse**2)
            k_parallel = u/length*rest_energy-r/2
            q_parallel = k_parallel+r
            ek = sqrt(m*m+k_parallel**2+transverse**2)
            eq = sqrt(m*m+q_parallel**2+transverse**2)
            close(eq-ek, u)
            if transverse == 0:
                close(ek, low)
            else:
                assert ek > low


def massless_test():
    """Logarithm of one exact opposite-arc summand of the numerator."""
    b, c, length, tilt = 1., 1.5, 1.04, 2.
    delta = .04  # 1 + cosine of the angle, zero would kill the square
    eta = length/sqrt(2*tilt*(2-delta))
    xi = tilt*eta
    target = xi+tilt*eta
    costs = []
    for p in (2**12, 2**16, 2**20, 2**24, 2**28):
        def grid(z):
            return round(z*p/(2*pi))*2*pi/p
        k1 = grid(xi*(-1+delta)/sqrt(p))
        k2 = grid(xi*sqrt(delta*(2-delta))/sqrt(p))
        w, v = grid(eta*sqrt(p)), sqrt(k1*k1+k2*k2)
        u, square = w-v, 2*w*(v-k1)
        assert b*b < square < c*c and u > 0
        matrix = v*w/4*(1+k1/v)**2
        assert matrix > 0
        cost = p*v+tilt*u+2*(sqrt(u)+1/u)+6*log(p)-log(matrix)
        cost += 2*(c*c-b*b)**2/((square-b*b)*(c*c-square))
        cost += log(-expm1(-p*v))+log(-expm1(-p*w))
        costs.append(cost/sqrt(p))
    assert all(x > y > target for x, y in zip(costs, costs[1:]))
    assert costs[-1]-target < .02 and target > b*sqrt(tilt)
    print(f"massless one-pair cost / sqrt(P) toward {target:.7f}",
          *(round(z, 6) for z in costs))


def dispersion_test():
    m, b, c = 1., 1., 1.5
    y = 1/(3+sqrt(9+3*b*b/(m*m)))
    x = .5*(1-sqrt(1-4*y))
    cstar = 1/6
    d = ((b*b+m*m/y)/(cstar*(1-3*y)))**.25
    symmetric = ((b*b+4*m*m)/(cstar*.25))**.25
    assert d < .95*symmetric
    # Independent one-dimensional scan of exact lattice dispersion at
    # the chosen direction, without using the Taylor polynomial.
    observed, clocks = [], []
    for h in (.04, .01, .0025):
        def crosses(r):
            return any((r*r/h -
                        (energy(h, m, (r*i/(400*sqrt(h)),)) +
                         energy(h, m, (r*(400-i)/(400*sqrt(h)),)))**2)
                       >= b*b for i in range(1, 201))
        lo, hi = d*.8, d*1.25
        assert not crosses(lo) and crosses(hi)
        for _ in range(35):
            mid = (lo+hi)/2
            if crosses(mid):
                hi = mid
            else:
                lo = mid
        observed.append(hi/d)
        length = .5*(b+c)
        r = ((length**2+m*m/y)/(cstar*(1-3*y)))**.25
        def rounded_square(p):
            k, q = [round(z*r*p/(2*pi*sqrt(h)))*2*pi/p for z in (x, 1-x)]
            u = energy(h, m, (k,))+energy(h, m, (q,))
            return (k+q)**2-u*u
        if h == .04:
            # At this coarse period, rounding loses the lower band edge.
            assert rounded_square(5) < b*b
        p = round(20/(h*sqrt(h)))*h
        assert b*b < rounded_square(p) < c*c
        # The fixed mesh energy window g=2m already sees the vacuum.
        e0 = energy(h, m, (0.,))
        clocks.append(h*h*2*(2*m)**2/(2*e0*(2*m-2*e0)))
    assert abs(observed[-1]-1) < .002
    assert abs(observed[-1]-1) < abs(observed[0]-1)
    close(clocks[-1], 48/m**2, rel=2e-6)
    print(f"spacelike onset d={d:.9f}  lattice scan / d",
          *(round(z, 7) for z in observed))
    print("threshold logarithm times h^2", *(round(z, 6) for z in clocks))


if __name__ == "__main__":
    offset_test(.8)
    offset_test(0.)
    order_test()
    fixed_period_test()
    coefficient_test()
    spacelike_cost_test()
    massless_test()
    dispersion_test()
    print("scalar transfers checks passed")
