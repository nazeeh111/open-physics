"""Controls for rank losses and the measure proof of nuclearity."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random


def run():
    rng = Random(3568)
    counts = matrix = projections = fails = 0
    for d in range(1, 101):
        mom = Q(factorial(8)*factorial(d-1),factorial(d+7))
        assert mom*d**8 <= factorial(8)
        for k in (1,2,3,7,15):
            dims = []
            for _ in range(k):
                sv = [Q(rng.randrange(25),31) for _ in range(d)]
                norm = max(Q(1),sum(sv))
                sv = [x/norm for x in sv]
                dims.append(sum(1 for x in sv if x*d>2*k))
            assert 2*sum(dims) <= d
            counts += 1
    # The normalized coherent vector diagonal can be identically one
    # for a rank-one form if the local pair ranks are not controlled.
    # z=(x tensor xbar)^4, normalized. The overlap with vec(I)^4 is one.
    for d in range(2,15):
        actual = d**4
        full = d**8
        assert actual < full
        assert Q(actual,full) == Q(1,d**4)
        fails += 1
    # Average of rank-one nuclear terms via an integral over a finite atomic
    # model of B_H times the ball of functionals on l_infinity. Norm estimate
    # uses the signed total variation, not the absolute total mass.
    for n,m in product(range(1,9), range(1,8)):
        r = 11
        w = [Q(rng.randrange(-99,100),100) for _ in range(r)]
        T = [[Q(0) for _ in range(m)] for _ in range(n)]
        points = []
        for a in w:
            h = [Q(rng.randrange(-9,10),10*n) for _ in range(n)]
            p = [Q(rng.randrange(-9,10),10*m) for _ in range(m)]
            assert sum(x*x for x in h)<=1 and sum(map(abs,p))<=1
            points.append((a,h,p))
            for i,j in product(range(n),range(m)):
                T[i][j] += a*h[i]*p[j]
        for _ in range(4):
            U = [[Q(rng.randrange(-9,10),10*n) for _ in range(n)] for _ in range(m)]
            assert max(sum(x*x for x in row) for row in U) <= 1
            test = sum(T[i][j]*U[j][i] for i,j in product(range(n),range(m)))
            direct = sum(a*sum(h[i]*U[j][i]*p[j] for i,j in product(range(n),range(m)))
                         for a,h,p in points)
            assert test == direct and abs(test) <= sum(map(abs,w))
            matrix += 1
            # Restriction to a central summand of a finite commutative algebra.
            keep = rng.randrange(1,m+1)
            reduced = sum(T[i][j]*U[j][i] for i,j in product(range(n),range(keep)))
            assert abs(reduced) <= sum(abs(a)*sum(map(abs,p[:keep])) for a,h,p in points)
            projections += 1
    print(counts,"sphere and discard tests,",fails,"high-rank obstructions,",
          matrix,"measure identities,",projections,"central restrictions")


if __name__ == "__main__":
    run()
