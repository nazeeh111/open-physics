"""Checks of the center-quotient projection and affine allowance."""
from fractions import Fraction as Q
from itertools import product


def test(sign, alpha, p):
    # The true sign seen at both boundaries is fixed by the fine record.
    # Forgetting the sign preserves neither conditional independence nor
    # the original mean. A good heat observation is center invariant.
    prior = {1: p, -1: 1-p}
    tilted = {s: w*(1+sign*s*alpha) for s, w in prior.items()}
    Z = sum(tilted.values())
    weights = {s: w/Z for s, w in tilted.items()}
    mean = sum(s*w for s, w in weights.items())
    variance = sum(w*(s-mean)**2 for s, w in weights.items())
    assert variance == 1-mean**2 and variance > 0
    assert weights[1] != weights[1]**2
    for y in (Q(1, 4), Q(3, 4)):
        observed = {s: w*y for s, w in weights.items()}
        norm = sum(observed.values())
        assert sum(s*w for s, w in observed.items())/norm == mean


if __name__ == "__main__":
    cases = ratios = 0
    for args in product((-1, 1), (Q(1, 4), Q(1, 2), Q(3, 4)), (Q(1, 3), Q(1, 2), Q(3, 4))):
        test(*args)
        cases += 1
    for a, b, h in product(range(1, 35), range(1, 23), (0, 1, 7)):
        f, d, k = Q(a, 7), Q(b, 9), Q(h, 5)
        F0, F1 = f+d+k, f+k
        r = (F1-k)/(F0-k)
        assert F1 == r*F0+(1-r)*k
        assert f*f/((f+2*d)*d) == r*r/((1-r)*(2-r))
        ratios += 1
    print(cases, "biased quotient tests,", ratios, "shifted pressure identities")
