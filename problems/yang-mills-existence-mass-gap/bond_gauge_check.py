"""Rational one-bond identities, including a finite invariant node model."""
from fractions import Fraction as Q
from itertools import product

def variance(values, weights):
    total = sum(weights)
    mean = sum(v*w for v, w in zip(values, weights))/total
    return sum((v-mean)**2*w for v, w in zip(values, weights))/total


def gaussian():
    count = wrong = 0
    for d in range(2, 30):
        for a in range(1, d):
            r = Q(a, d)
            beta = r/(1-r*r)
            k = 2/(1+r)
            assert 1/(1+k/(2*beta)) == r
            assert 2*(1+r)*beta*(1/(r+r*r)-1/(r+1)) == k
            wrong += 1/(1+k/beta) != r
            count += 1
    return count, wrong


def angular():
    s, t = Q(1, 3), Q(1, 5)
    alpha, delta = (1-s)/(4*s), (t-s*s)/(4*s*s)
    assert (alpha, delta) == (Q(1, 2), Q(1, 5))
    count = 0
    for a,b in product(range(-12,13), repeat=2):
        q = (alpha*(a+b)**2+delta*(a-b)**2)/4
        assert Q(a*a+b*b, 10) <= q <= Q(a*a+b*b, 4)
        count += 1
    return count


def finite_pair():
    # One raw bit per gauge frame, and one gauge-invariant residue per node.
    # The two positive invariant messages need not agree.
    count = 0
    for H in (2, 3, 4):
        states = tuple(product(range(H), range(H)))
        for a, b, c in product((1, 2, 5), repeat=3):
            def law(x, y, g):
                delta = (x[0] - y[0] - g) % H
                return (a+x[1])*(b+y[1])*(c+(x[1]==y[1]))*(1+delta)
            # Both endpoint messages depend only on invariant residues.
            for x,y in product(states, repeat=2):
                raw = sum(law(x,y,g) for g in range(H))
                swept = sum(law(x,(g,y[1]),0) for g in range(H))
                assert raw == swept
                count += 1
    return count


if __name__ == "__main__":
    print("angular coefficient bounds:", angular())
    print("Gaussian equalities and missing factors:", *gaussian())
    print("swept finite-node rows:", finite_pair())
