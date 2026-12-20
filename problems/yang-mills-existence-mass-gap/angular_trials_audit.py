#!/usr/bin/env python3
"""Exact controls for the phase extremum, using only the standard library.

The comparison family has an extra vacuum and H = I + 3P on C^2.  P ranges
over rank-one projections.  The version with an angular variable tensors
the excited space with L^2 of a circle and takes P_+ = r exp(i theta).
These examples test particular steps of the proof.  They do not implement
the Wilson limit or a Lorentz-covariant field theory.
"""

from fractions import Fraction as Q
from itertools import product


def ray_weights(ray, vector):
    """Squared norms in (I-P) and P for triples encoding (a, b + i c)."""
    a, b, c = ray
    x, y, z = vector
    size = a*a + b*b + c*c
    low = Q((a*y-b*x)**2 + (a*z-c*x)**2, size)
    high = Q((a*x+b*y+c*z)**2 + (b*z-c*y)**2, size)
    assert low + high == x*x + y*y + z*z
    return low, high


def moments(low, high):
    return low + 4*high, low + 16*high


def common_polynomials(rays):
    # Every finite sum of energy polynomials on constant trials is
    # (I-P)c + Pd.  At the ray of c, the low component must vanish.
    zero = high_only = 0
    for c, d in product(rays, repeat=2):
        low, _ = ray_weights(c, c)
        _, high = ray_weights(c, d)
        first, second = moments(low, high)
        if first == 0:
            zero += 1
        else:
            assert second / first == 4
            high_only += 1
    assert zero and high_only
    print("Polynomial trials at ray of c, vanishing and ratio four", zero, high_only)


def angular_trials(rays):
    # Start from e_1 + P_+ e_2.  Four angles integrate its squared inner
    # products exactly, since their Fourier weights belong to {-1,0,1}.
    unit = ((1, 0), (0, 1), (-1, 0), (0, -1))
    excesses = []
    for ray in rays:
        values = [ray_weights(ray, (1, Q(x, 2), Q(y, 2))) for x, y in unit]
        low, high = (sum(column)/4 for column in zip(*values))
        a, b, c = ray
        assert low == Q(a*a + 4*b*b + 4*c*c, 4*(a*a+b*b+c*c))
        assert Q(1, 4) <= low <= 1
        # The common polynomial (4-E)/3 removes the high component.
        first, second = moments(low, 0)
        assert second == first > 0
        # Perturb that polynomial by epsilon*(E-1)/3 at g = 2.
        for epsilon in (Q(1, 8), Q(1, 4)):
            first, second = moments(low, epsilon**2 * high)
            excesses.append((epsilon, 2*first-second))
    minima = [min(value for e, value in excesses if e == eps)
              for eps in (Q(1, 8), Q(1, 4))]
    assert minima == [Q(1, 8), Q(-1, 4)]
    # With overlapping angular modes, or with a zero multiplier on a
    # positive-energy component, the projected trial can vanish.
    assert ray_weights((2, 1, 0), (1, Q(1, 2), 0))[0] == 0
    assert ray_weights((1, 0, 0), (1, 0, 0))[0] == 0
    print("Circle samples, minimum excess at leakage 1/8 and 1/4", len(rays), *minima)


def ground_preparations():
    # Lebesgue phases on [0,1].  The normalized densities are k on a
    # length 1/k interval at the designated endpoint, zero elsewhere.
    for k in (1, 2, 8, 64, 1024):
        h = Q(1, k)
        # Left endpoint, energy 1 and section x.  Each first moment is
        # positive, yet the limiting denominator at x=0 is zero.
        first = k*h**3/3
        assert 0 < first == Q(1, 3*k*k)
        # Right endpoint, energy 1+x and constant section 1.
        m1 = k*(4-(2-h)**2)/2
        m2 = k*(8-(2-h)**3)/3
        assert 2-h < m2/m1 < 2
    print("Endpoint controls at k", k, "denominator", first, "ratio", m2/m1)


def moving_tails():
    # Spectral mass drifts to zero and infinity while a common window
    # carries a positive amount of mass.  Check the tail estimate at
    # a=1/8, b=8, M0=M2=7/4 and delta=1, including the limiting measure.
    a, b = Q(1, 8), Q(8)
    bound = Q(7, 4)*(a + 1/b)
    assert bound < Q(1, 2)
    for n in range(129):
        poles = [(Q(1), Q(1)), (Q(1, n) if n else Q(0), Q(1, 2))]
        if n:
            poles.append((Q(n), Q(1, 4**n)))
        mass, first, second = (sum(w*e**p for e, w in poles) for p in range(3))
        assert max(mass, second) <= Q(7, 4) and first >= 1
        assert sum(w*e for e, w in poles if e < a or e > b) <= bound
        assert sum(w for e, w in poles if a <= e <= b) >= 1/(2*b)
    print("Moving tail measures, first moment bound outside [1/8,8]", n+1, bound)


if __name__ == "__main__":
    samples = [v for v in product(range(3), range(-2, 3), range(-2, 3)) if any(v)]
    common_polynomials(samples)
    angular_trials(samples)
    ground_preparations()
    moving_tails()
