"""Independent exact finite tests for the pinned periodic-corrections review.

Run with python3 -B periodic_corrections_audit.py. Only the standard library
is needed. The spin chain and the abstract spectral family are controls.
Neither is a measurement on the proposed Wilson trajectory.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, isqrt, prod


def interpolation():
    """Interpolate numerator polynomials over a common denominator."""
    count = 0
    for n, period in [(47, 188), (48, 196), (56, 224)]:
        assert 4*n <= period and n*(n+1) >= 12*period
        nodes = [Q(2*j, period)-1 for j in range(1, n+1)]

        def den(z):
            return prod(1-x*z for x in nodes)

        def blaschke(z):
            return prod(z-x for x in nodes)/den(z)

        # Polynomial numerator interpolation, independently of the residues.
        factors = [den(x) / prod(x-y for y in nodes if y != x) for x in nodes]

        def weights(z):
            b = blaschke(z)
            out = [b*v/(z-x) for x, v in zip(nodes, factors)]
            for t in (Q(-1, 4), Q(2, 5)):
                # Reproducing kernel for the disk. This tests the remainder
                # as well as every coefficient used in evaluation.
                val = sum(l/(1-t*x) for x, l in zip(nodes, out))
                assert val == (1-b*blaschke(t))/(1-t*z)
            return out

        for u in (Q(1, 3), Q(1, 101)):
            differences = [b-a for a, b in zip(weights(-u), weights(u))]
            assert sum(map(abs, differences)) <= 8**n
            assert all((-1)**(n-j)*w > 0 for j, w in enumerate(differences, 1))
            count += n
    # A fixed comparison direction across lags would be insufficient.
    # At R=192, u=1/3 and n=48, both constant folds (0 and 1) defeat it.
    x = Q(99, 100)
    assert x**64 - x**128 > 6*Q(2, 5)**6  # e > 5/2, L/2 > 6, M <= 2
    return count


def full_strip():
    """Use tan(delta)=1/147 so every mapped node is rational."""
    n, scale = 55, 147
    # d/R = 2*atan(1/scale)/pi, bounded using 3 < pi < 22/7.
    t = Q(1, scale)
    assert n*(n+1)*Q(7, 11)*(t-t**3/3) > 12
    assert n*2*t/3 < Q(1, 4)
    v, angle = Q(1, 4), Q(0)
    radii = []
    for j in range(1, n+1):
        angle = (angle+t)/(1-angle*t)
        r = (1-angle)/(1+angle)
        assert Q(2, 5) < r < 1-4*j*t/3
        radii.append(r)
    # Monotonicity on [-v,v] follows from this worst pair of endpoints.
    assert sum((1-r*r)/((r+v)*(1+r*v)) for r in radii) > 1/(radii[-1]-v)
    count = 0
    for j, rj in enumerate(radii, 1):
        for i, ri in enumerate(radii[:j-1], 1):
            assert (ri-rj)*(i+j) >= (1-ri*rj)*(j-i)
            count += 1
    return count


def physical_strips():
    """Compare an actual periodic law against independent spectral formulas."""
    spin = (-1, 1)
    rho = Q(2, 3)
    # Physical mesh 1/9, b=1/3, P=12. All subsequent times are mesh units.
    p, b = 108, 3
    z = 1+rho**p

    @cache
    def k(t, i, j):
        return (1+i*j*rho**t)/2

    def raw(a, c, mark, s):
        """Sum the four marked sites under the cyclic spin law."""
        gaps = (c-a, 2*a+s, c-a, p-2*c-s)
        assert min(gaps) > 0 and sum(gaps) == p
        value = Q(0)
        for spins in product(spin, repeat=4):
            u, v, w, x = spins  # times -c, -a, a+s, c+s
            prob = prod(k(t, m, n) for t, m, n in
                        zip(gaps, spins, spins[1:]+spins[:1]))/z
            value += prob*mark(v, u)*mark(w, x)
        return value

    # This mark lies on two actual slots 1+1/9 and 1+1/3.
    def mark(x, y):
        return 1+2*x+3*y+5*x*y

    a, c, end = 10, 12, 36
    r = p-2*end
    vals = [raw(a, c, mark, s) for s in range(r+1)]
    assert vals[0] != vals[-1]
    # Inserted kernel between strip boundaries, in the energy basis.
    f = {}
    for i, j in product(range(2), repeat=2):
        f[i, j] = sum(l**i*q**j*k(a-b, l, x)*mark(x, y)*k(c-a, x, y)
                      *k(end-b-c, y, q)
                      for l, x, y, q in product(spin, repeat=4))/2
    assert f[0, 1]**2 != f[1, 0]**2
    zero = f[0, 0]**2 + f[1, 1]**2*rho**(4*b+r)
    pos = (f[0, 1]**2+f[1, 0]**2)*rho**(2*b)
    for s, v in enumerate(vals):
        adj = raw(end-c, end-a, lambda x, y: mark(y, x), s)
        assert adj == vals[r-s]
        assert v+adj == (2*zero+pos*(rho**s+rho**(r-s)))/z

    # An odd real mark around physical time 1 folds without adding a partner.
    r_odd = p-36
    vals = [raw(8, 10, lambda x, y: Q(y-x, 2), s) for s in range(r_odd+1)]
    assert vals[0] > 0
    for s, v in enumerate(vals):
        assert v/vals[0] == (rho**s+rho**(r_odd-s))/(1+rho**r_odd)
    return r+1, r_odd+1


def thermal_involution():
    """Solve exact grid matching on three finite energies and trace the flips."""
    R = 64*3**2
    xs = (Q(1, 8), Q(1, 2), Q(7, 8))

    def entry(j, x):
        return (x**j+x**(R-j))/(1+x**R)

    # Barycentric coordinates of (1/2,1/3) inside the three folded readings.
    pts = [(entry(1, x)-Q(1, 2), entry(2, x)-Q(1, 3)) for x in xs]
    def wedge(a, b):
        return a[0]*b[1]-a[1]*b[0]

    areas = [wedge(pts[i-2], pts[i-1]) for i in range(3)]
    probs = [v/sum(areas) for v in areas]
    assert min(probs) > 0 and sum(probs) == 1
    levels = [prod(x for i, x in enumerate(xs) if (state >> i) & 1)
              for state in range(8)]
    assert levels.count(max(levels)) == 1
    partition = sum(x**R for x in levels)
    def flip(state, i):
        sign = (-1)**((state & ((1 << i)-1)).bit_count())
        return sign, state ^ (1 << i)

    for state, i, j in product(range(8), range(3), range(3)):
        a, si = flip(state, i)
        b, sj = flip(state, j)
        c, sij = flip(si, j)
        d, sji = flip(sj, i)
        assert sij == sji
        if i == j:
            assert a*c == 1 and sij == state
        else:
            assert a*c == -b*d and sij != state
    def trace(s):
        return sum(w*levels[state]**(R-s)*levels[flip(state, i)[1]]**s
                   for state in range(8) for i, w in enumerate(probs))/partition

    for s in (0, 1, 2, 3, 4, R//2):
        assert trace(s) == trace(R-s) == sum(w*entry(s, x) for w, x in zip(probs, xs))
        if s <= 2:
            assert trace(s) == Q(1, s+1)
    assert trace(4) != Q(1, 5)
    assert sum(w*x for w, x in zip(probs, xs)) != Q(1, 2)
    return len(levels), R


def endpoint():
    """Compare the filtered and unfiltered endpoint defects at three edges."""
    cases = 0
    for n in [2, 5, 17, 101, 1001]:
        for rho in [Q(1, 2), Q(1, 4)]:
            vals = [1+rho**j for j in range(n-2, n+3)]
            c, b, a = vals[:3]
            if rho == Q(1, 4) and n >= 5:
                assert 2*b*b < a*(a+c)
            c, b, a = [x-2*y+z for x, y, z in zip(vals, vals[1:], vals[2:])]
            t = (2*b*b-a*(a+c))/(3*a+4*b+c)
            assert t/(b-a) == 1/(3+1/rho)
            cases += 1
        # C(j) = 1/(j+1), unfiltered. Its ratio has an exact rational form.
        a, b, c = Q(1, n+1), Q(1, n), Q(1, n-1)
        t = max(0, 2*b*b-a*(a+c))/(3*a+4*b+c)
        assert t/(b-a) == Q(n*n-n-1, 4*n*n-n-2)
        cases += 1
    return cases


def uniformity():
    """Finite inequalities in the nonuniform spectral control in the report."""
    # m^7 <= 7! * binom(m+6,7), e^2 < 9 and e^-2 < 1/2.
    assert all(m**7 <= factorial(7)*comb(m+6, 7) for m in range(1, 100))
    assert 9*(factorial(7)*2**8+2) < 2**25
    for power in range(40, 121):
        r = 3*2**power
        n = 2*(isqrt(64*r-1)+1)
        assert 4*n <= r and (3*n+25)**3 < (r-n)**2
    for root in range(2, 20):
        j = root**4
        # Logarithm of the high atom contribution with gamma = 1/4.
        assert 2*root**3-root**2 >= root**3 and root**3 < j*j
    return 81


def thin_spectrum():
    """A p=1 instance of the shifted Laguerre estimate, in exact units."""
    count = 0
    for l in (128, 256, 512, 1024, 4096):
        r, delta, degree = l*l, Q(8, l), l**3//2**14
        assert (Q(l, 16))**2 == 8*degree*delta
        # b_p = 1 by RE/2 + 1/E >= sqrt(2R). C = 2 in (8.4)
        # for a=1 by summing the bounds for the Laguerre coefficients.
        exponent = delta+1/delta+Q(l, 16)+Q(4*degree, r)-l
        assert exponent < -l//2 and 6*(degree+1) < 2**(l//2)
        for s in (0, 1, l, isqrt(l**3), r//2):
            base = Q(2*s*(r+1), 2*r+1+2*r*s)
            assert 0 <= base <= 1-Q(1, 3*(1+s))
            count += 1
    return count


if __name__ == "__main__":
    print("independent signed interpolation differences", interpolation())
    print("full-strip node pairs", full_strip())
    print("periodic spin-law lags, paired and odd", *physical_strips())
    print("exact thermal involution dimension, period", *thermal_involution())
    print("endpoint cases", endpoint())
    print("dyadic nonuniform-tail control scales", uniformity())
    print("thin-spectrum scale and lag pairs", thin_spectrum())
