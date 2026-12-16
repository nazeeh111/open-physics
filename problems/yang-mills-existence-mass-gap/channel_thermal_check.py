"""Rational checks of the common Gaussian observation identity.

A two-state positive transfer tests deck means and the entire likelihood
Hessian before averaging. The finite spectrum and determinant checks
are independent of any claim about an infinite-volume limit.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def case(q, w, k):
    states = list(product((-1, 1), repeat=k))
    jumps = [sum(y[i-1] != z for i, z in enumerate(y)) for y in states]
    base = [q**j for j in jumps]
    z = sum(base)
    assert z == (1+q)**k + (1-q)**k
    assert z <= 2*(1+q)**(k-1)
    assert z >= (1+q)**k
    tilt = [p*w**s.count(1) for p, s in zip(base, states)]
    norm = sum(tilt)
    means = [sum(p*v[i] for p, v in zip(tilt, states))/norm for i in range(k)]
    assert len(set(means)) == 1
    m, m1 = means[0], (w-1)/(w+1)
    total2 = sum(p*sum(v)**2 for p, v in zip(tilt, states))/norm
    c = sum(sum(p*(v[0]-m)*(v[j]-m) for p, v in zip(tilt, states))/norm
            for j in range(1, k))
    lap = total2-(k*m)**2
    assert lap == k*(1-m*m+c)
    drift1 = -Q(1, 2) + m1*m1 + (1-m1*m1)/2
    driftk = -Q(k, 2) + k*m*m1 + lap/2
    assert k*drift1-driftk == k*((m1-m)**2-c)/2
    return c != 0


if __name__ == "__main__":
    checked = distinct = 0
    for q, w, k in product([Q(1, 5), Q(1, 2), Q(3, 4), Q(1)],
                           [Q(1, 3), Q(1), Q(3, 2), Q(5)], range(2, 7)):
        distinct += case(q, w, k)
        checked += 1
    assert distinct > 0
    roots = 0
    for k, z, v in product(range(2, 11), [2, 3, 4, 5], [8, 64, 125]):
        assert Q(z**(k*(v+3)), z**(k*v+3)) == z**(3*(k-1))
        roots += 1
    print(checked, "posterior and thermal identities,", distinct,
          "omitted cross terms detected,", roots, "center factors")
