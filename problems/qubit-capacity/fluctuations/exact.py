"""Exact checks for the one- and two-register fluctuation tests. No packages."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

TARGET = F(10127, 15000)
LEVELS = (F(1, 2), F(2, 3), TARGET)


def exp_minus(t):
    """Rational enclosure by inverting the positive Taylor series for exp(t)."""
    assert 0 <= t <= 16
    lo = term = F(1)
    for j in range(1, 51):
        term *= t / j
        lo += term
    hi = lo + term * t / 51 / (1 - t / 52)
    return 1 / hi, 1 / lo


def nine_points():
    points = list(product((0, 2, 4), repeat=2))
    for a, low in zip(LEVELS, (897, -326, -445), strict=True):
        lo = hi = F(0)
        for p, q in product(points, repeat=2):
            r2 = sum((x - y)**2 for x, y in zip(p, q))
            x, y = exp_minus((1 - a*a) * r2 / 2)
            factor = 1 - a*a*r2
            # Multiplication by a negative factor reverses the two bounds.
            lo += min(factor*x, factor*y)
            hi += max(factor*x, factor*y)
        lo /= len(points)
        hi /= len(points)
        assert F(low, 1000) < lo < hi < F(low+1, 1000)
        assert hi - lo < F(1, 10**17)
        assert (hi < 0) == (3*a*a > 1)
        print(f"a={a}  B in ({low/1000:.3f}, {(low+1)/1000:.3f}), about {float(lo):.12f}")


def multiply(z, w):
    x, y = z
    u, v = w
    return x*u-y*v, x*v+y*u


def conjugate(z):
    return z[0], -z[1]


def inner(v, w):
    terms = [multiply(conjugate(x), y) for x, y in zip(v, w, strict=True)]
    return sum(t[0] for t in terms), sum(t[1] for t in terms)


def finite_w():
    # Use the exact equatorial outcome law before independent spin flips.
    c, s = F(3, 5), F(4, 5)
    for m in range(2, 13):
        for a in LEVELS:
            re = im = F(0)
            for k in range(m+1):
                prob = F(comb(m, k)*(m-2*k)**2, m*(2**m))
                z = (prob, F(0))
                for j in range(m):
                    z = multiply(z, (c, (-1 if j < k else 1)*a*s))
                re += z[0]
                im += z[1]
            assert re == c**m - (m-1)*a*a*s*s*c**(m-2) and im == 0
    print("Finite W characteristic function checked for 2 through 12 qubits.")


def walsh(coeff):
    """Transform the sign distribution into all its subset moments."""
    half = 1
    while half < len(coeff):
        for start in range(0, len(coeff), 2*half):
            for j in range(start, start+half):
                x, y = coeff[j], coeff[j+half]
                coeff[j], coeff[j+half] = x+y, x-y
        half *= 2
    return coeff


def separable():
    subsets = 0
    for m in range(1, 10):
        for kappa in (F(0), F(2, 3), F(1), F(8, 5)):
            probs = [(1-kappa + kappa*F((m-2*x.bit_count())**2, m)) / (2**m)
                     for x in range(2**m)]
            assert sum(probs) == 1
            if kappa <= 1:
                assert min(probs) >= 0
            elif m % 2 == 0:
                assert min(probs) < 0
            moments = walsh(probs)
            assert moments[0] == 1
            for mask, value in enumerate(moments[1:], 1):
                assert value == (2*kappa/m if mask.bit_count() == 2 else 0)
                subsets += 1

        for a in (F(0), F(2, 5), *LEVELS):
            alpha, beta = (1+a)/2, (1-a)/2
            kappa = a*a/(2*alpha*beta)
            assert (kappa <= 1) == (3*a*a <= 1)
            assert (kappa <= beta/alpha) == ((1+a)**2 <= 2)
            assert 2*alpha*beta*kappa/m == a*a/m
            mean = var = tv = delta = F(0)
            for k in range(m+1):
                mass = comb(m, k)*alpha**(m-k)*beta**k
                ratio = ((m-k)*beta/alpha + k*alpha/beta)/m
                assert ratio >= beta/alpha
                mean += mass*ratio
                delta += mass*max(F(0), kappa-ratio)
                var += mass*(ratio-1)**2
                tv += mass*abs(ratio-1)/2
            assert mean == 1 and var == a*a/(m*alpha*beta)
            assert tv*tv <= var/4
            if kappa <= 1:
                assert delta <= tv
                assert (delta == 0) == ((1+a)**2 <= 2)
    print(f"{subsets} sign moments and the diagonal bounds through nine qubits passed.")


def three_excitations():
    # Use unnormalized complex Gaussian-integer vectors. Multiplying the
    # cycle by all three squared norms restores the unit-vector convention.
    one, zero, i = (1, 0), (0, 0), (0, 1)
    v1, v2, v3 = (one, zero), (one, one), (one, i)
    cycle = multiply(multiply(inner(v1, v2), inner(v2, v3)), inner(v3, v1))
    scale = 1
    for v in (v1, v2, v3):
        scale *= inner(v, v)[0]
    assert tuple(F(t, scale) for t in cycle) == (F(1, 4), F(1, 4))
    coeff = [one]
    for v in (v1, v2, v3):
        new = [zero for _ in range(len(coeff)+1)]
        for j, z in enumerate(coeff):
            for offset, w in enumerate(v):
                x, y = multiply(z, w)
                old = new[j+offset]
                new[j+offset] = (x+old[0], y+old[1])
        coeff = new
    assert coeff == [one, (1, 1), i, zero]
    masses = [F((x*x+y*y)*factorial(k)*factorial(3-k), 12)
              for k, (x, y) in enumerate(coeff)]
    assert masses == [F(1, 2), F(1, 3), F(1, 6), 0]
    print("Two-register normalization and complex cycle (1+i)/4 passed.")


def interval():
    # Lower bounds in the covariance argument. Square only positive sides.
    assert 3 < (3-2*F(5, 8))**2  # (3-sqrt(3))/2 > 5/8
    assert F(3, 8)*F(33, 100) > (F(1, 7) + F(5, 8)*F(1, 3))**2
    # Squared inner products between the three different unit directions.
    one, zero, i = (1, 0), (0, 0), (0, 1)
    lines = [(one, zero), (one, one), (one, i)]
    for v in lines:
        weight = F(factorial(2), 3)
        for w in lines:
            if w == v:
                continue
            a, b = inner(v, w)
            overlap = F(a*a + b*b, inner(v, v)[0]*inner(w, w)[0])
            assert overlap == F(1, 2)
            weight *= 1-overlap
        assert weight == F(1, 6)
    # The radial statistic has two incompatible bounds. Use fifth powers
    # to avoid taking any approximate roots in the strict comparison.
    s = F(1, 10**9)
    z = (1-s)/3
    assert F(33, 100) <= z < F(1, 3)
    q, t = 2*z+s, 84
    r = s/q
    assert 0 < r < 1 and F(t, t+21) == F(4, 5)
    target = (1+t*s)**3/(1+t*q)**5
    central = (r+5*r*r)/(6*q)
    upper_fifth = F(21, t**5)*(3*central)**4
    assert upper_fifth < F(152, 10**11)**5
    assert target > F(166, 10**11)
    print("At 3a^2=1-10^-9, mixture < 1.52e-9 and target > 1.66e-9.")


if __name__ == "__main__":
    nine_points()
    finite_w()
    separable()
    three_excitations()
    interval()
