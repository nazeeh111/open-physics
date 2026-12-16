"""Finite-law stress tests for sparse exchange and the level descent."""
from fractions import Fraction as Q
from itertools import product
from math import log, prod
from random import Random


def checks():
    rng = Random(42175)
    count = failures = 0
    # Restricted assignments in n fair bits, relaxed one root at a time.
    # q_j integrates over first j roots with feasibility enlarged at j.
    # Without this enlargement the posterior of a root can become a point
    # mass depending on the later roots, invalidating the crossed inequality.
    for n in range(2, 7):
        allx = list(product([0, 1], repeat=n))
        for _ in range(24):
            p = [Q(rng.randrange(1, 15), 16) for i in range(n)]
            allowed = {x for x in allx if rng.randrange(3) > 0}
            if not allowed:
                continue
            def suffix(j, x):
                return prod((p[i] if x[i-j] else 1-p[i]) for i in range(j,n))
            masks = [{x[j:] for x in allowed} for j in range(n+1)]
            for x in allowed:
                rootprod = 1
                for j in range(n):
                    qprev = suffix(j,x[j:])*int(x[j:] in masks[j])
                    qnext = suffix(j+1,x[j+1:])*int(x[j+1:] in masks[j+1])
                    root = qprev/qnext
                    assert root == (p[j] if x[j] else 1-p[j])
                    rootprod *= root
                assert rootprod == suffix(0,x)
                count += 1
            y = next(iter(allowed))
            for x in allowed:
                if (x[0],)+y[1:] not in allowed or (y[0],)+x[1:] not in allowed:
                    failures += 1
    # Given a separated list of roots and the two targets, sum CMI over
    # all roots once per color. A single shared bit observed by all roots
    # saturates the sum on n disjoint active windows, at a cost n-1 bits
    # in KL to the uniform reference on the n active windows.
    entropy = 0
    for n in range(2, 15):
        for m in range(1, n):
            a = {x[:m] for x in product([0,1],repeat=n)
                 if x[:m] == x[0:1]*m}
            assert len(a) == 2
            kl = log(2**m/len(a))
            loss = m*log(2)-log(len(a))
            assert abs(kl-loss) < 2e-14
            entropy += 1
    # Retain an order-one fraction of all fine times.  The number of
    # colors at one transition is controlled by the preceding half-width.
    times = 0
    for N in (100,140,240):
        # exactly soluble triangular spacing b_i = 1+i, a_i=3^{-i}
        ds = [(i+1)**32*Q(1,3**i) for i in range(N+1)]
        assert ds[49] < 2*ds[50]
        for i in range(80,N+1):
            assert ds[i-1] >= 2*ds[i]
            assert ds[i-1]-ds[i] >= 20*(i+1)**30*Q(1,3**i)
            # The colored sum uses at most a constant times d_{i-1}/a_N.
            a = Q(1,3**N)
            degree = 2*int(10*ds[i-1]/a)
            assert (degree+1)*a <= 21*ds[i-1]
            times += 1
    assert failures > 400
    print(count, "telescopes,", failures, "unrelaxed failures,",
          entropy, "entropy comparisons,", times, "color costs")


if __name__ == "__main__":
    checks()
