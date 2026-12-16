"""Finite checks for overlapping strips, including independent asymmetry tests.

The integer matrix comparisons are exact. Affinities, entropies, and
logarithmic inequalities also use floating-point arithmetic.
"""
from fractions import Fraction as Q
from itertools import product
from math import log, sqrt, fsum


def mul(A, B):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def powers(A, n):
    P = [None, A]
    for _ in range(n-1):
        P.append(mul(P[-1], A))
    return P


def audit():
    slices = wrong_floor = flags = sweeps = 0
    # K has normalized Perron vector proportional to u, with all
    # complementary eigenvalues z. Unequal u tests the marginal terms.
    for u, z in product([(1,2), (1,2,4), (1,1,2,3)], [Q(1,5), Q(7,10), Q(39,40)]):
        n = len(u)
        K = [[z*(i == j) + (1-z)*x*y/sum(q*q for q in u)
              for j,y in enumerate(u)] for i,x in enumerate(u)]
        P = powers(K, 19)
        W = lambda t: 1+(n-1)*z**t
        for t in range(5,20):
            assert sum(P[t][i][i] for i in range(n)) == W(t)
            m = [P[t][i][i]/W(t) for i in range(n)]
            h = fsum(x*log(x) for x in m)
            for v in range(2,t-1):
                joint = [[P[v][i][j]*P[t-v][j][i]/W(t)
                          for j in range(n)] for i in range(n)]
                assert [sum(r) for r in joint] == m
                data = [(joint[i][j], m[i]*m[j], P[v][i][j])
                        for i,j in product(range(n),repeat=2)]
                aff = fsum(sqrt(x*y) for x,y,_ in data)
                info = fsum(x*log(x/y) for x,y,_ in data)
                score = fsum(x*log(k) for x,_,k in data)
                assert aff*aff*W(t) <= 1+1e-12
                assert info >= log(W(t))-1e-12
                assert 2*log(W(t))+h-log(W(t-v))-1e-12 <= score
                assert score <= h+log(W(v))+1e-12
                # Shorter periods cannot replace the period in the floor.
                wrong_floor += info < log(W(v))-1e-6
                slices += 1
    for j, H in product(range(1,60), range(4,44)):
        assert Q(H,4)-1+j*(1-Q(H,2)) <= -Q(j*H,4)
        flags += 1
    # For an uneven circle partition, summing the surviving path length
    # exactly over all offsets gives the length of the circle.
    for n in range(4,101):
        for r in range(1,n//4+1):
            widths = [r]*(n//r)
            widths[-1] += n % r
            edges = {}
            start = 0
            for d in widths:
                edges[(start+d-1) % n] = d
                start += d
            assert len(edges)*r <= n
            assert max(edges.values()) <= 2*r
            assert sum(edges.get(i,0) for i in range(n)) == n
            sweeps += 1
    assert wrong_floor > 500
    print(slices,"two-slice laws,",wrong_floor,"incorrect shorter floors,",
          flags,"occupied column inequalities,",sweeps,"uneven partitions")


if __name__ == "__main__":
    audit()
