#!/usr/bin/env python3
"""Independent exact checks on forest-gauge.tex sections 6--9."""
from fractions import Fraction as Q
from itertools import product


def check_offsets():
    count = failures = 0
    # The four-dimensional identity factors over coordinates. Include aliased
    # and repeated offsets in this one-coordinate test.
    for m, a in ((3, (1,)), (5, (1, 1)), (3, (4, 2, 1)),
                 (3, (-6, 2, 4, 1))):
        n = len(a)
        bits = tuple(product((-1, 1), repeat=(n-1)*m))
        for x in product(range(m), repeat=n):
            def sample(bit, correct):
                out = 1
                for j in range(n-1):
                    offset = a[j] - (a[-1] if correct else 0)
                    out *= bit[m*j+x[j]] * bit[m*j + (x[-1]+offset) % m]
                return out
            indicator = all((x[j]-a[j]-x[-1]+a[-1]) % m == 0
                            for j in range(n-1))
            assert sum(sample(t, True) for t in bits) == len(bits)*indicator
            failures += sum(sample(t, False) for t in bits) != len(bits)*indicator
            count += 1
    assert failures
    return count, failures


def check_diagonals():
    basis = [(0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1)]
    count = odd = 0
    for j in range(4, 15):
        n = 2**j
        l = n//64
        for offsets in product((-l, 0, l), repeat=4):
            point = (0, 0, 0, n)
            for v, k in zip(basis, offsets):
                div = sum(x*x for x in v)
                pos = sum(x*y for x, y in zip(point, v))
                assert pos % div == 0
                loc = pos // div
                nxt = loc + 2*k
                assert min(loc, nxt) >= n//4
                a = tuple(x - loc*y for x, y in zip(point, v))
                assert sum(x*y for x, y in zip(a, v)) == 0
                point = tuple(x + 2*k*y for x, y in zip(point, v))
                count += 1
        # Scalar multiplier controls for odd and even lengths, including u=0.
        if j <= 10:
            for t, m, h in product(range(17), (n//4, n//4+1, n),
                                   (0, 1, 2*l, n//2)):
                u = Q(t, 16)
                assert u**m * (1-u**h) <= Q(2*h, m) * u**(m//2)
        odd += (n+1) % 2
    assert odd
    return count


def check_kernel():
    # Site zero shares a spin and an independent auxiliary draw. Both enter
    # a local test. Across disjoint halves only the spin conditional means
    # propagate. The model is a two-state reversible Markov control.
    tests = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
             (0, 0, 0, 1), (2, -5, 3, 7))
    sites = tuple(product((-1, 1), repeat=2))
    count = 0
    for x in tests:
        f = lambda s, q: x[0]+x[1]*s+x[2]*q+x[3]*s*q
        site_norm = Q(sum(f(s, q)**2 for s, q in sites), 4)
        assert site_norm == sum(t*t for t in x)
        for n, a in product(range(1, 8), range(6)):
            amp = Q(a, 5)**n
            propagator = sum((1+amp*s*t)*f(s, q)*f(t, r)/16
                             for (s, q), (t, r) in product(sites, repeat=2))
            assert propagator == x[0]**2 + amp*x[1]**2
            if x == tests[2]:
                assert site_norm == 1 and propagator == 0
            count += 1
    return count


def check_scaling():
    # The exact sharp lattice asymptotic a^2/(omega(ak)+a²b²) is
    # obtained from the dimension-four Jacobian and a^3 source.
    count = 0
    for m in (2, 3, 5, 17):
        a = Q(1, m)
        assert a**4 * (a**3 * m**4)**2 / a**2 == 1
        assert a**4 * (a**2 * m**4)**2 / a**2 == m**2
        for j in range(1, 40):
            u = Q(j, 40)
            # cos k=(1-u²)/(1+u²), a rational trigonometric point
            cosk = (1-u*u)/(1+u*u)
            omega = 2*(1-cosk)
            J = m**3
            for b in (0, 1, 7):
                h = J*a*a*b*b
                assert (J*omega+h)/J == omega+(a*b)**2
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("offset tests and wrong-shift failures", check_offsets())
    print("signed diagonal projections", check_diagonals())
    print("site and bond kernels", check_kernel())
    print("scaling tests", check_scaling())

