#!/usr/bin/env python3
"""Independent finite controls for Transverse averages and bounded spacelike transfers.

Only standard-library arithmetic is used.  No packet or project state is modified.
These tests exercise the scalar mechanisms, not the analytic or Wilson inputs.
"""

from cmath import exp as cexp
from fractions import Fraction as R
from itertools import product
from math import comb, exp, factorial, isclose, isqrt, log, sqrt


def require(test):
    if not test:
        raise AssertionError("independent bounded-transfer control failed")


def stress_shells():
    # Build the covariance on the six independent rest components as an
    # operator on symmetric matrices, including both off-diagonal entries.
    def projector(a, b, c, d, spin):
        scalar = R((a == b) * (c == d), 3)
        whole = R((a == c) * (b == d) + (a == d) * (b == c), 2)
        return whole - scalar if spin == 2 else scalar

    count = 0
    for spin, mass, boost in product((0, 2), (R(1, 7), R(8)),
                                     (R(3, 2), R(7), R(1, 13))):
        ch, sh = (boost + 1 / boost) / 2, (boost - 1 / boost) / 2
        e, p = mass * ch, mass * sh
        require(e * e - p * p == mass**2)
        for i, j in product(range(3), repeat=2):
            mixed = sh**2 * (ch if i == 2 else 1) * (ch if j == 2 else 1)
            mixed *= projector(2, i, 2, j, spin)
            if i != 2 and j != 2:
                expected = p**2 / (2 * mass**2) if i == j and spin == 2 else 0
                require(mixed == expected)
            elif i == j:
                require(mixed == (e*p)**2 * R(2 if spin else 1, 3) / mass**4)
            else:
                require(mixed == 0)
            count += 1
    # The null polarization k_mu k_nu projects to zero in a rotated frame.
    for n in ((R(2, 3), R(-2, 3), R(1, 3)), (R(-3, 5), R(4, 5), R(0))):
        require(sum(x*x for x in n) == 1)
        null_mixed = [-R(25, 49)*x for x in n]
        null_proj = [sum(((i == j)-n[i]*n[j])*null_mixed[j] for j in range(3))
                     for i in range(3)]
        require(null_proj == [0, 0, 0])
        require(any(null_mixed))
    print("Rest projectors and boosted entries", count)


def first_term():
    # Exact orthogonal Hadamard blocks. With constant unit external vectors
    # the variations of the individual rectangle coefficients grow like
    # sqrt(n), even though every translated matrix element has norm <= 1.
    # Distinct differences encode the rectangles without cancellations.
    for n in (4, 16, 64):
        h = [[(-1)**((i & j).bit_count()) for j in range(n)] for i in range(n)]
        require(all(sum(x*y for x, y in zip(h[i], h[k])) == n*(i == k)
                    for i, k in product(range(n), repeat=2)))
        coeff = {(R(i, n)-2*j): R(h[i][j], n*isqrt(n))
                 for i, j in product(range(n), repeat=2)}
        require(len(coeff) == n*n and max(coeff) < 2)
        require(sum(map(abs, coeff.values())) == isqrt(n))
        for t in (-17.0, 0.0, 3.125):
            require(abs(sum(a * cexp(1j*float(v)*t) for v, a in coeff.items())) <= 1+1e-12)
        # Negative half-time integration of every mode, checked using a
        # finite interval closed form with a controlled tail.
        u, damping, length = 4.375, 0.5, 80.0
        total = sum(a/(damping+1j*(v-u)) for v, a in coeff.items())
        finite = 0j
        for v, a in coeff.items():
            slope = damping+1j*(v-u)
            finite += float(a) * (1-cexp(-slope*length)) / slope
        require(abs(total-finite) < 1e-12)
        for s in (0.5, 0.03125):
            measured = sum(a/(s*damping+1j*s*(v-u)) for v, a in coeff.items())
            # Spatial Jacobian and inverse curl supply four further powers.
            require(abs(measured*s - total) < 1e-12)
            require(abs(measured*s**(-4) - total*s**(-5)) < 1e-8)
    print("Separated first frequencies with rectangle variation", [2, 4, 8])


def shells_and_rates():
    # An infinite inverse-square-integrable example has atoms of weights
    # sigma^2/(j(j+1)), with inverse-square mass exactly 1.  The slow
    # convergence prevents a spurious extra fixed power at theta=1.
    for k in (6, 12, 24, 48):
        b = R(1, 2**k)
        masses = [R(1, 4**j) for j in range(1, 2*k+1)]
        weights = [s**2/(j*(j+1)) for j, s in enumerate(masses, 1)]
        y2 = sum(w/(s*(s+b*b)**2) for s, w in zip(masses, weights))
        require(sum(w/s**2 for s, w in zip(masses, weights)) == R(2*k, 2*k+1))
        require(R(1, 4*k*(k+1)) <= b*b*y2 < R(1, 4))
        # Test the shifted radial comparison, including the boundary
        # close to a rest point, where unshifted spatial momentum is tiny.
        for mass2 in masses:
            energy = sqrt(float(mass2)) * (1+2**-24)
            s = 1.25*energy
            r2 = energy**2 - float(mass2)
            moved = (energy+s)**2 - float(mass2)
            require(moved >= s*s and moved**3.5 >= s*s*r2**2.5)
    # Endpoint tilt in the finite trace. Wrong end gives a different cut.
    for period in (20, 60, 160):
        v0, padding, low, high = period/2-1, 2.0, 0.25, 1.75
        measured = exp(-2*padding*high - 2*(v0-padding)*low)
        moved = measured * exp(2*padding*(high-low))
        require(isclose(moved, exp(-2*v0*low), rel_tol=1e-13, abs_tol=0))
        require(moved > exp(-2*v0*high))
        u = R(5, 4)
        z = u/R(int(v0))
        require((1-z)/period + z/2 == (1+u)/period)
    # Uniform character law on [0,1], with a zero-probability minimizer.
    # A continuous energy a+x is detectable arbitrarily near the minimum.
    a = 0.25
    for p in (100, 1000):
        mass = exp(-a*p)*(1-exp(-p))/p
        require(isclose(-log(mass)/p, a+log(p)/p, rel_tol=1e-14))
        require(-log(mass*exp(-0.125*p))/p > a+0.125)
    print("Inverse moment, shifted charge and thermal endpoint controls passed")


def geometric_support():
    # Real null coordinates.  A hyperbola U V = -B^2 is sent to the
    # diagonal U = -B^2/V.  The real square pulls back to a causal diamond.
    count = 0
    for k in range(1, 9):
        b = R(1, 2**k)
        ratio = R(2**(k+3))
        lower, upper = b/ratio, b*ratio
        t_max, center = (upper-lower)/2, (upper+lower)/2
        for u, v in product((lower/2, lower, 2*lower, b, upper/2, upper, 2*upper),
                            repeat=2):
            t, r = (u-v)/2, (u+v)/2
            square = lower < u < upper and lower < b*b/v < upper
            require(square == (abs(t)+abs(r-center) < t_max))
            require(square == (lower < r-abs(t) and r+abs(t) < upper))
            count += 1
    # Collinear minimizing frame with fixed positive transfer frequency.
    # Build examples in lightcone coordinates, including a null input.
    for k, m2, t in product((2, 6, 12), (0, R(1, 8192)), (0.125, 1., 10.)):
        b = 2.**-k
        c = (b*b+0.25)/2
        r = sqrt(t*t+b*b)
        d = sqrt(c*c+b*b*m2)
        energy = c/(r+t) + r*m2/(d+c)
        parallel = (energy*t-c)/r
        require(isclose(energy**2-parallel**2, float(m2), abs_tol=1e-14))
        require(isclose((energy+t)**2-(parallel+r)**2, float(m2)+0.25, abs_tol=1e-12))
        require(energy >= b*b/(2*(r+t)))
    print("Null-coordinate diamond cases", count)


def angular_parameters():
    # The angular weights give strictly positive mean projector eigenvalues.
    # Integrate x=cos(angle) against dx/2 exactly by binomial expansion.
    for m in range(13):
        i0, i2 = (sum((-1)**j * R(comb(m, j), 2*j+1+offset)
                      for j in range(m+1)) for offset in (0, 2))
        require(i0-i2 > 0 and (i0+i2)/2 > 0)
        require(i0-i2 == i0 * R(2*m+2, 2*m+3))
        for k in range(m):
            require(sum((-1)**i * comb(m, i)*(i+1)**k for i in range(m+1)) == 0)
        require(sum((-1)**i * R(comb(m, i), i+1)
                    for i in range(m+1)) == R(1, m+1))
        # At sigma>=0 the same signed sum of resolvents has a closed form.
        for b2, sigma in product((R(1, 4), R(1, 4096)), (R(0), R(1, 512), R(2))):
            raw = sum((-1)**i * R(comb(m, i))/(sigma+(i+1)*b2) for i in range(m+1))
            denominator = 1
            for i in range(m+1):
                denominator *= sigma+(i+1)*b2
            require(raw*denominator == factorial(m)*b2**m)
            require(raw*(sigma+b2)**(m+1) <= factorial(m)*b2**m)
    # Stress test the strict exponent choices of the single-point corollary.
    for theta in (R(0), R(1, 2), R(1)):
        g = 1-theta/2
        for beta in (R(i, 31) for i in range(32)):
            if 1-g < beta < min(1, 2*g):
                delta = min(g+beta-1, 2*g-beta)*R(99, 100)
                gamma = (max(delta+1-beta, (delta+beta)/2) + g)/2
                require(gamma < g and min(gamma+beta-1, 2*gamma-beta) > delta)
    # Angular suppression alone leaves a loss near eta=1.  In the
    # finite-difference repair the derivative order grows but is fixed
    # before B varies.
    for h in (R(0), R(1, 3), R(1)):
        require(2-h + (h-3) == -1)
    for eta in (R(1, 2), R(9, 10), R(99, 100), R(999, 1000)):
        n = int(9/(1-eta))
        require((2*n+1)*(1-eta) - 5 > 12)
        require(2*(n+4)+2-8 == 2*n+2)
    print("Angular projector moments, signed differences and boost exponents passed")


if __name__ == "__main__":
    stress_shells()
    first_term()
    shells_and_rates()
    geometric_support()
    angular_parameters()
