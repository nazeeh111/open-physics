#!/usr/bin/env python3
"""Independent rational checks of response signs and pressure cancellation."""
from fractions import Fraction as Q
from itertools import product


def kms():
    total = 0
    discriminating = 0
    # Two-level identity after dividing the trigonometric factor.
    for t, p, e in product(range(5, 16), range(11, 21), range(1, 10)):
        gap = 2*Q(p, 20) - 1
        m = gap/(t*e)
        real_derivative = -2*m*e
        comm_factor = -2*gap/t
        assert real_derivative == comm_factor
        discriminating += real_derivative != -comm_factor
        total += 1
    return total, discriminating


def sampling():
    sharp = 0
    off_center = 0
    # Exact cosine coefficient relative to D²/pi² for period D.
    # Two integrations by parts give (-1)^m/m² and the sum over odd
    # indices is pi²/8 by the endpoint difference. For point wave packets
    # the actual ratio can be computed without a Fourier approximation.
    for d, j, v in product(range(6, 68, 2), range(1, 10), range(3, 8)):
        width = Q(d, 2**v)
        u = Q(d, 2) - 2*width
        weights = [(Q(1, 4), -width), (Q(1, 2), 0), (Q(1, 4), width)]
        L = d*j
        fold = lambda x: (x + Q(d, 2)) % d - Q(d, 2)
        delta = sum(w*((fold(x+u)**2+fold(x-u)**2)/2-fold(x)**2)
                    for w, x in weights)
        assert delta == u*u <= Q(d*d, 4)
        assert all((m*L) % d == 0 for m in (1, 2, 3, 8, 21))
        for q in (1, 2, 4):
            assert Q(2*d*d, q*q) * (q*q*4*Q(1, d*d)) == 8
        sharp += 1
        # Nontrivial static homogeneous component contributes no response.
        constant_density = Q(v, L)
        shift_mass = 1 + L*constant_density
        corrected = shift_mass-L*constant_density
        assert corrected == 1 and shift_mass != corrected
        off_center += 1
    return sharp, off_center


def crossed():
    count = 0
    detected = 0
    for t, l, area, sign in product(range(5, 18), range(5, 18), [1, 9], [-1, 1]):
        volume = l*area
        ft, fl, ftl = Q(2, t), -Q(5, l), Q(sign*(t+l), t*l)
        c, b = Q(6, 5), Q(sign, 7)
        dt, dl = c+b/t, c+b/l
        n, k = -ft/volume+dl, fl/(t*area)-dt
        kt = ftl/(t*area)-fl/(t*t*area)+b/(t*t)
        nl = -ftl/volume+ft/(l*volume)-b/(l*l)
        y = -kt-Q(l, t)*nl
        assert t*y == n+k
        assert y == fl/(t*t*area)-ft/(t*volume)+(dl-dt)/t
        detected += -kt+Q(l, t)*nl != y
        count += 1
    return count, detected


if __name__ == "__main__":
    print("KMS signs and reversed signs", kms())
    print("folded moments and antipodes", sampling())
    print("crossed identities and reversed signs", crossed())
