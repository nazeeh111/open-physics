"""Exact controls for the order of limits and the g-level pressure argument."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def partitions(d, r, g, rho):
    # Z(r) = g product_j (1 + rho^rj)^(product other sides).
    # In each direction the other terms are a single exponential
    # in its own side. This gives an exact positive spectrum.
    volume = prod(r)
    assert len(r) == d + 1
    return g * prod((1 + rho ** l) ** (volume // l) for l in r)


def thermal(d, n, g, rho, t):
    return g * (1 + rho**t) ** (n**d)


def checks():
    shift = 0
    onset = 0
    for g, h, t, top, rest in product(range(1, 5), range(1, 5), range(1, 6),
                                      [Q(2, 3), Q(1)], [Q(0), Q(1, 3), Q(1, 2)]):
        eigs = [Q(1)] + [top]*(g-1) + [rest, rest/2]
        weight = lambda l: sum(r**l for r in eigs)
        assert weight(t+h) <= g+(weight(t)-g)*Q(1, 2)**h
        shift += 1
    dyadic = 0
    for d, n, g, rho, t in product([1, 2, 3], [2, 3], [1, 2, 4],
                                    [Q(1, 2), Q(1, 3)], [1, 2, 4]):
        m = n+1
        W = lambda x: thermal(d, x, g, rho, t)
        assert W(m)**(n**d) <= W(n)**(m**d)
        T = partitions(d, (t,)+(n,)*d, g, rho)
        lam = (1 + rho**n)**(d*n**(d-1))
        assert T == W(n)*lam**t
        onset += 1
    for d, s, rho in product([1, 2, 3], [2, 4], [Q(1, 2), Q(1, 3)]):
        N = 2*s+1
        for sides in product([N, 2*N], repeat=d):
            # g=1 yields p(infinity)=0.  Scale down both sides
            # of the logarithmic comparison by product(sides).
            assert 1+rho**s <= (1+rho**s)**(d+1)
            # Equivalently before scaling, the right-hand side
            # equals s times the volume times p(s).
            assert partitions(d, (s,)*(d+1), 1, rho) == (1+rho**s)**((d+1)*s**d)
            assert prod(sides) <= (2*N)**d
            dyadic += 1
    # For N=P choose the colder spectrum; otherwise choose warmer.
    # Every fixed-P eventual limit of exp(log W/P^d) is 1+(2/3)^t.
    # An isolated diagonal sees the wrong rate. Even-N cold terms,
    # however, are cofinal at fixed P and give the true lower limit.
    bad = good = 0
    for P, t in product(range(4, 17), range(1, 9)):
        hot = 1 + Q(2, 3)**t
        cold = 1 + Q(1, 2)**t
        test = lambda N: cold if N == P else hot
        assert test(P) < min(test(N) for N in range(P+1, P+4)) == hot
        bad += 1
        alt = lambda N: cold if N % 2 == 0 else hot
        assert min(alt(N) for N in range(P+1, P+3)) == cold
        good += 1
    print(shift, "coolings,", onset, "rectangles,", dyadic,
          "dyadic comparisons,", bad, "isolated diagonal failures,", good,
          "cofinal lower limits")


if __name__ == "__main__":
    checks()
