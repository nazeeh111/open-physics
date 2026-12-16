#!/usr/bin/env python3
"""Rational tests of angular pressure sampling and the omitted endpoints."""
from fractions import Fraction as F
from itertools import product

q, c, theta = F(15, 13), F(20, 13), F(35, 64)
kappa = (q**-3 - c**-1)/(q**-3-q**-4)
assert q**3 < c < q**4
assert kappa == F(15, 1352)
assert 35 + 64/c - 99/q == -F(46, 5)
assert 35*q**4 + 64*(q/c)**4 - 99 == -F(1909215, 114244)


def check_words():
    s = F(3923032811993, 10**13)
    assert s+s*s+kappa*s**3 > theta
    s_lo = s - F(1, 10**13)
    assert s_lo+s_lo*s_lo+kappa*s_lo**3 < theta
    weights = (1+s+kappa*s*s, 1+kappa*s, kappa)
    controls = 0
    for flags in product((0, 1), repeat=8):
        d = [F(1)]
        for good in flags:
            d.append(d[-1]*(s_lo if good else 1/q))
        z = [sum(w*x for w, x in zip(weights, d[i:])) for i in range(7)]
        for j in range(6):
            good = d[j+1]+d[j+2]+kappa*d[j+3] <= theta*d[j]
            if all(flags[j:j+3]):
                assert good
            if not flags[j]:
                assert not good
            assert z[j+1] <= (s if good else 1/q)*z[j]
            controls += 1
    return controls


def endpoint_mass():
    # Test the Stieltjes kernel on a single downward jump. Every positive
    # superposition inherits the bound. No cancellation at an endpoint is assumed.
    wt = (F(35, 13**4) + F(64, 20**4) - F(99, 15**4))/4
    assert wt < 0
    checks = 0
    for r in (3, 7, 16, 29):
        for k in range(20*4, 21*r*4):
            t = F(k, 4)
            w = F(35, 4)*max(0, min(t/13, r)**4-(t/15)**4)
            w -= F(64, 4)*max(0, min(t/15, r)**4-(t/20)**4)
            if t <= 13*r:
                assert w == wt*t**4
            if t <= 15*r:
                assert w <= wt*t**4
            else:
                assert w <= 0
            checks += 1
    return checks


if __name__ == "__main__":
    print(check_words(), "switches")
    print(endpoint_mass(), "single jumps")
