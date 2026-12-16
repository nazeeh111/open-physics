"""Discrete exact controls for logarithmic regularity and amplitude bins."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def scales(n, rates):
    # A(u+1)=max(B(u+1), A(u)-N) for discrete slopes. B(0)=A(0)=0.
    a = b = misses = 0
    for r in rates:
        old = a
        b -= r
        a = max(b, a-n)
        assert 3 <= old-a <= n
        if a > b:
            misses += 1
            assert old-a == n
    assert (n-3)*misses <= -b-3*len(rates)


def bins():
    n = 0
    for k in range(1, 10):
        b = [2**j for j in range(k)]
        for x in [Q(2)**j for j in range(-3, k+5)]:
            for radius in [Q(2)**r for r in range(-4, 5)]:
                # No shared endpoint when using half-open bands.
                assert sum(radius <= x/v < 2*radius for v in b) <= 1
            for cut in [1, 2, 4, 8]:
                assert sum(x/v for v in b if x/v < cut) <= 2*cut
            n += 1
    # Distinguishes closed bands at a boundary shared between two dyadic bins.
    assert sum(1 <= Q(2, v) <= 2 for v in (1, 2)) == 2
    return n


def commutators():
    # Exact multiplier bound ||ad_P^3|| on unit diagonal entries.
    count = 0
    for i,j in product(range(-8,9), repeat=2):
        c3 = sum(comb(3,r)*i**r*(-j)**(3-r) for r in range(4))
        assert c3 == (i-j)**3 and abs(c3) <= 8*8**3
        count += 1
    return count

if __name__ == "__main__":
    n = 0
    for N in (6, 8, 12, 30):
        for rates in product((3, 4, 7, 20), repeat=6):
            scales(N, rates)
            n += 1
    print(n, "frequency profiles,", bins(), "dyadic bands,",
          commutators(), "commutator controls")
