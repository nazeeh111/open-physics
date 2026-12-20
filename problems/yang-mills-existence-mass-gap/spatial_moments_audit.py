"""Independent finite and spectral controls for the pinned spatial-moments review.

Run with python3 -ISB work/ym20/spatial_moments_audit.py.  Uses no files.
These tests do not estimate the infrared spectrum of a Wilson theory.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, exp, factorial, lgamma, log, pi, sqrt


def links(axes, time_sign):
    """Build an oriented square walk and store each link in positive orientation."""
    result = set()

    def square(a, b):
        x = [0] * 4
        for step in (a, b, -a, -b):
            i = abs(step) - 1
            if step < 0:
                x[i] -= 1
            result.add((tuple(x), i))
            if step > 0:
                x[i] += 1
        assert x == [0] * 4

    j, k, l = axes
    for a, b in product((time_sign, j), (k, l)):
        for e, f in product((-1, 1), repeat=2):
            square(e * a, f * b)
    assert len(result) == 40
    for axis in axes:
        for sign in (-1, 1):
            square(time_sign, sign * axis)
    assert len(result) == 44
    return result


def stencils():
    for axes, reflection in product(permutations((2, 3, 4)), (-1, 1)):
        edges = links(axes, reflection)
        assert all(-1 <= x[0] <= x[0] + (i == 0) <= 1 for x, i in edges)
    # A whole block contributes one pair per term. Check all time choices,
    # using unions only to bound the separation across different blocks.
    for K, r in product(range(1, 6), repeat=2):
        t, d, R = 2, 2, 2
        width = 2 * (t + (K + 1) * d)
        P = 4 * (r * (width + R) // 2 + 1)
        support = set()
        for j in range(-r, r):
            c = (2 * j + 1) * (width + R) // 2
            for k in range(K + 1):
                for sign in (-1, 1):
                    anchor = c + sign * (t + k * d)
                    assert 0 < (1 if j >= 0 else -1) * anchor < P // 2
                    sites = {(3 * anchor + offset) % (3 * P) for offset in (-1, 0, 1)}
                    assert sites.isdisjoint(support)
                    support.update(sites)
    print("12 oriented link sets, 25 periodic time layouts")


def signed_differences():
    # Test a rank-one Fourier mode. The unreflected kernel is -v_i v_j cos;
    # reflection of J supplies the second minus. Use the exact Taylor
    # coefficient of b^(2k+2), and check lower powers cancel separately.
    for p, v in [((2, -3, 1), (1, 0, 2)), ((1, 1, 3), (2, 2, 6))]:
        for k in range(7):
            power = 2 * (k + 1)
            result = 0
            for i, j in combinations(range(3), 2):
                terms = []
                for a in range(k + 1):
                    coeff = (-1) ** (k - a) * comb(k, a)
                    base = a * p[0]
                    terms.extend(((base + p[i], coeff * v[j]),
                                  (base + p[j], -coeff * v[i]),
                                  (base, coeff * (v[i] - v[j]))))
                for n in range(0, power + 1, 2):
                    moment = sum(u * w * (x - y) ** n for x, u in terms for y, w in terms)
                    if n < power:
                        assert moment == 0
                result += F((-1) ** (power // 2) * moment, factorial(power))
            norm = sum(x*x for x in p) * sum(x*x for x in v) - sum(x*y for x, y in zip(p, v))**2
            assert result == p[0] ** (2 * k) * norm
            assert (result > 0) == (v[0] == 1)
    print("14 signed reflected curl stencils, including 7 longitudinal null tests")


def projectors():
    # Covariant projector directly in the moving frame. No boost matrix.
    count = 0
    for x, y, z in product((-2, -1, 0, 1, 2), repeat=3):
        p = (5, x, y, z)
        u2 = x*x + y*y + z*z
        s = p[0]**2 - u2

        def q(i, j):
            return F(p[i]*p[j], s) - (1, -1, -1, -1)[i] * (i == j)

        def covariance(i, j):
            return q(0, 0) * q(i, j) / 2 + q(0, i) * q(0, j) / 6

        assert F(2, 3) * q(0, 0)**2 == F(2*u2*u2, 3*s*s)
        curl = sum((u2 * (i == j) - p[i] * p[j]) * covariance(i, j)
                   for i, j in product(range(1, 4), repeat=2))
        assert curl == F(u2**2, s)
        average = sum(covariance(i, i) for i in range(1, 4)) / 3
        assert average == F(5*u2, 9*s) + F(2*u2*u2, 9*s*s)
        count += 1
    print(f"{count} covariant projector contractions")


def spectrum():
    # rho=s^2 ds. At fixed u=|p|, ds=2E dE. Put v=u/E in the inner
    # integral and integrate powers of v from zero to one.
    # M_t is expressed in units of 1/(pi^2 t^8).
    mass = (F(5, 5) - F(3, 7)) / 9 * F(factorial(7), 2 * 2**8)
    assert mass == F(5, 8)
    for k in range(33):
        coeff = (F(1, 2*k+7) - F(1, 2*k+9)) / (2 * (2*k+1))
        assert coeff == 1 / (4 * (2*k+1) * F(2*k+7, 2) * F(2*k+9, 2))
        if not k:
            assert coeff * factorial(9) / 2**10 / mass == 9
    # t=d, k large. Floating point only for the asymptotic comparison.
    k = 10**6
    value = exp(2*k + lgamma(2*k+10) - (2*k+10)*log(2*(k+1)) +
                3.5*log(k) - log(float(mass)*(2*k+1)*(2*k+7)*(2*k+9)))
    expected = sqrt(pi) * exp(-2) / 5
    assert abs(value / expected - 1) < 6e-6
    print(f"33 mass integrals, H0=9 at t=d, k^(7/2)Hk={value:.9g}, limit {expected:.9g}")


def single_scale():
    # Test an atom at mass squared s using z=s/a^2. Dominate the radial
    # numerator by x^5 and integrate exactly with y=1/(1+x), n=6.
    for j in range(-20, 21):
        root = F(2)**j
        z, y = root**2, 1 / (1 + root)
        integral = sum((-1)**i * comb(5, i) * y**(6+i) / (6+i) for i in range(6))
        assert 0 < z*z*integral <= min(z*z/2772, 1/(6*z))
    # For the continuous s^2 ds model at K=m^2, the normalized integral
    # against 63*pi^2*dnu is Beta(10,2). Split at energy B=m*a.
    for m in range(1, 26):
        y = F(m, m+1)
        low = y**10/10 - y**11/11
        high = F(1, 110) - low
        window = F(3, 2) - F(1, m*m)
        assert 0 < low/63 <= window/4
        assert 0 < high <= F(1, 2*m*m)
    print("41 atomic kernel bounds, 25 exact energy splits with tail")


def phases():
    # A continuous mixture with H_k(y) affine in y and different optimizers
    # at k=1 and k=2. Neither endpoint has a probability atom.
    a = [F(3, 4)**(2*k) for k in (1, 2)]
    b = [4*F(1, 2)**(2*k) for k in (1, 2)]
    lo, hi = sum(a), sum(b)
    assert hi == F(5, 4) < sum(map(max, a, b)) == F(337, 256)
    power = 1024
    integrated = (hi**(power+1) - lo**(power+1)) / ((power+1)*(hi-lo))
    assert (F(99, 100) * hi)**power < integrated < hi**power
    print("Uniform phase mixture, max of sum 5/4, sum of maxima 337/256")


def constants():
    # curl-weight, Sections 4 and 5. n=6 illustrates the size, with no
    # assumption that the physical polynomial exponent is less than six.
    r, n = 2**-10, 6
    K = 4 + 2**(n+1) + 4 * 3**n * (2*(n+2)/r)**(n+2)
    log_eta = -log(4*K) - 4*pi/r * (log(4) + 2*log(4*K))**2
    log_u = -93*log(2) - max(0, 2*n*(log(n)-1))
    log_cn = -2*n*log(2) + 2*(log_eta + log_u - log(2))
    log_rot = log(693*pi*pi/2) - 12*log(2) + 2*(log_eta + log_u - log(4))
    assert abs(log_rot - log_cn - log(693*pi*pi/8)) < 1e-6
    print(f"log10(c6)={log_cn/log(10):.3f}, log10(c_rot)={log_rot/log(10):.3f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This review requires assertions.")
    stencils()
    signed_differences()
    projectors()
    spectrum()
    single_scale()
    phases()
    constants()
