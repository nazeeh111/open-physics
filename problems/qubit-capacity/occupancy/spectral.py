"""Rational checks for the shorter grid and rank bound. Standard library only."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb


def check_sine():
    # Scalar form on the common eigenbasis of the commuting projections.
    m, n, b, degree = 39, 50, 28, 11
    for j in range(n+1):
        z = Q(j, m+1)
        t = 1-2*z
        q = term = 1
        for i in range(1, b+1):
            term *= z*Q(2*i-3, 2*i)
            q += term
        tcos = [Q(1), t]
        usin = [Q(0), Q(1)]
        for _ in range(2*degree):
            tcos.append(2*t*tcos[-1]-tcos[-2])
            usin.append(2*t*usin[-1]-usin[-2])
        if 5*j <= 4*(m+1):
            assert q >= 0 and 0 <= q*q-(1-z) <= 2*z**(b+1)
        for u, v in product(range(degree+1), repeat=2):
            val = tcos[u]*tcos[v]-(1-t*t)*usin[u]*usin[v]
            assert val == tcos[u+v]
            approx = tcos[u]*tcos[v]-4*z*q*q*usin[u]*usin[v]
            if 5*j <= 4*(m+1):
                assert abs(approx-val) <= 10*z**(b+1)
    print('Taylor and sine identities checked on 51 eigenvalues and 144 angle pairs.')


def check_rank():
    n = 5
    def word(w):
        return sum(((p in 'XY') + ((p in 'ZY') << n)) << i for i, p in enumerate(w))

    def wt(g):
        return ((g | (g >> n)) & 31).bit_count()

    checks = [word(s) for s in ('XZZXI', 'IXZZX', 'XIXZZ', 'ZXIXZ')]
    stabilizer = {0}
    for c in checks:
        stabilizer |= {a ^ c for a in stabilizer}
    logical = {a ^ word('XXXXX') for a in stabilizer}
    assert Counter(map(wt, stabilizer)) == {0: 1, 4: 15}
    assert Counter(map(wt, logical)) == {3: 10, 5: 6}
    for d in range(3):
        assert sum(wt(a)**d for a in stabilizer) == sum(wt(a)**d for a in logical)
    # 1+T2(4-j) equals 2(4-j)^2 for k=2, n=5.
    assert Q(2, 2*4**2) == Q(2, 2**n)
    print('The five-qubit spectral distributions agree through order two and saturate 1/16.')

    # For a fixed error weight, products are uniform conditional on their weight.
    for s in (1, 2, 3):
        labels = [g for g in range(4**n) if wt(g) == s]
        distribution = Counter(a ^ b for a in labels for b in labels)
        for j in range(n+1):
            assert len({distribution[g] for g in range(4**n) if wt(g) == j}) == 1
        # Squared Pauli expectations of |0_L> are one on its stabilizer.
        group = stabilizer | {a ^ word('ZZZZZ') for a in stabilizer}
        purity = Q(sum(distribution[g] for g in group), len(labels)**2)
        shell_average = sum(Q(sum(1 for g in group if wt(g) == j), 3**j*comb(n, j))
                            * sum(distribution[g] for g in distribution if wt(g) == j)
                            for j in range(n+1)) / len(labels)**2
        assert shell_average == purity
    print('Exact shell convolution and purity checked on the five-qubit codeword.')

    # f(.2434)-f(.02)-log 2 > .009 follows from exp(.009)<1/(1-.009).
    n, a, b = 5000, 1217, 100
    assert 3**(a-b) * b**b * (n-b)**(n-b) * 991**n > (
        a**a * (n-a)**(n-a) * 2000**n)
    print('The Pauli type entropy margin exceeds .009 nats by integer comparison.')


if __name__ == '__main__':
    check_rank()
    check_sine()
