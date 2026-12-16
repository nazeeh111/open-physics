"""Exact heat-tube step and interface tests for the toron comparison."""
from fractions import Fraction as Q
from math import ceil
from random import Random


def main():
    rng = Random(345677)
    n = bad = 0
    for m in (8, 16, 32, 1024):
        sigma = Q(1, m)
        phi = sigma**2
        M = 3*m
        for _ in range(6):
            # One order-one speed coexists with a small mean-square speed.
            speeds = [Q(1)]+[Q(rng.randrange(8), 7*m) for _ in range(M-1)]
            assert sum(x*x for x in speeds) <= M*sigma
            count = 0
            for x in speeds:
                k = 1+ceil(x*x/phi)
                h = phi/k
                assert (x/k)**2 <= h
                assert h <= sigma**2
                assert min(phi, h)/phi >= Q(1, k)
                if x*x > phi:
                    bad += 1
                count += k
                n += 1
            assert count <= 2*M+M/sigma
            assert phi*(sigma+sigma**2)/sigma**4 <= 2/sigma
            assert sigma*(sigma**2)/sigma**4 == 1/sigma
    assert bad == 24
    print(f"{n} exact tube and seam radii, {bad} rejected undivided fast steps")


if __name__ == "__main__":
    main()
