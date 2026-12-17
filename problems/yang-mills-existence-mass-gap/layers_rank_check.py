#!/usr/bin/env python3
"""Independent tests for the symmetry and counting steps of neutral-layers.md.

All finite calculations use integers. No Wilson low spectrum is inferred.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def shifted(s, t, h, sign=1):
    return tuple(sorted((sign*x+t) % h for x in s))


def count_orbits(h, k):
    sets = list(combinations(range(h), k))
    # An orbit of translations carries its annihilator of characters.
    # Directly check all one-dimensional stabilizers without floats.
    free = []
    cubic = {}
    for s in sets:
        stabilizer = [t for t in range(h) if shifted(s, t, h) == s]
        allowed = [p for p in range(h) if all((p*t) % h == 0 for t in stabilizer)]
        assert len(allowed)*len(stabilizer) == h
        if len(stabilizer) == 1:
            assert allowed == list(range(h))
            free.append(s)
            cubic[s] = min(shifted(s, t, h, sign)
                           for t in range(h) for sign in (-1, 1))
        if k == 2:
            assert len(stabilizer) == 1+(s[1]-s[0] == h//2)
    if k == 2:
        assert len(free) == h*(h-2)//2
    assert len(free) % h == 0
    # All independent signs and permutations include improper rotations.
    # Orbit representatives are unordered triples of dihedral representatives.
    reps = {}
    for triple in product(free, repeat=3):
        key = tuple(sorted(cubic[t] for t in triple))
        reps[key] = reps.get(key, 0)+1
    assert all(v <= 48*h**3 and 48*h**3 % v == 0 for v in reps.values())
    assert len(reps) == comb(len(set(cubic.values()))+2, 3)
    # The omitted period-two sector does obstruct odd momenta.
    if k == 2:
        assert shifted((0, h//2), h//2, h) == (0, h//2)
        assert (1*(h//2)) % h != 0
    print(f"H={h}, k={k}: {len(free)**3} free triples,"
          f" {len(reps)} orbits with cubic and translational invariance")


def elementary(values, k):
    e = [1]+[0]*k
    for v in values:
        for i in range(k, 0, -1):
            e[i] += v*e[i-1]
    return e[k-1], e[k]


def weighted_bound(h, k):
    # Perfectly correlated planes and rare zeros, including a sector with
    # e_k=0 and e_{k-1}>0. Dividing by e_k pointwise here would be invalid.
    good = [1]*(3*h//4)+[0]*(h//4)
    good_e = elementary(good, k)
    singular = [1]*(k-1)+[0]*(h-k+1)
    assert elementary(singular, k) == (1, 0)
    adversarial = [singular, [1]*h, [0]*h,
                   [Q(1, 4)]*h, [1]*(h//4-1)+[0]*(3*h//4+1)]
    bad_e = [elementary(x, k) for x in adversarial]
    eta = Q(1, 128)
    lower = (((Q(3, 4)-eta)*h)**k/factorial(k))**3/2
    for (u, x), (v, y), (w, z) in product(bad_e, repeat=3):
        # Probability 1/2 each on a good and arbitrary bad configuration.
        b = Q(good_e[1]**3+x*y*z, 2)
        loss = Q(3*good_e[0]*good_e[1]**2+u*y*z+x*v*z+x*y*w, 2)
        assert b >= lower
        assert loss <= 24*k*b/h
    print(f"H={h}, k={k}: {len(bad_e)**3} correlated two-point laws pass")

def exponential_test():
    h = 16384
    k = h//128
    # Replace Euler's number by 3 in the stated upper bound. Keep the
    # lower bound exact and include both sorting and orbit losses.
    lower = Q(95*k, 1)**(3*k) / (2*factorial(k)**3)
    periodic = 3*h*(3*h//k)**(5*k//2)
    assert periodic < lower/4
    assert (lower/2-periodic)/(48*h**3) > 2**k
    print(f"H={h}, k={k}: more than 2^{k} good cubic orbits"
          " after periodic loss from the analytic lower bound")


if __name__ == "__main__":
    for h, k in [(4, 2), (8, 2), (12, 2), (8, 4)]:
        count_orbits(h, k)
    for h in (256, 512, 1024):
        weighted_bound(h, h//128)
    exponential_test()
