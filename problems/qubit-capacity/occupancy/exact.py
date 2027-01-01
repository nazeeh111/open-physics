"""Exact certificates for the single-state criterion and the count comparison."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")


def lagrange(s):
    """Evaluation at zero from distinct positive integer coordinates."""
    return [prod(Q(j, j-i) for j in s if i != j) for i in s]


def moment(n, k):
    """Check both sides of the extremal moment comparison."""
    labels = range(1, n+1)
    support = min(combinations(labels, k+1), key=lambda s: sum(map(abs, lagrange(s))))
    coefficients = lagrange(support)
    L = sum(map(abs, coefficients))
    assert L > 1
    A = (L+1)/(L-1)
    y = [Q((-1)**j, 1)/L for j in range(k+1)]

    def f(x):
        val = sum(y[h]*prod(Q(x-j, i-j) for j in support if j != i)
                  for h, i in enumerate(support))
        return (1-val)*(A+1)/2

    assert f(0) == 0 and all(1 <= f(j) <= A for j in labels)
    if k % 2 == 1:
        assert all(1-2*f(j)/(A+1) < 0 for j in range(n+1, 2*n+2))
    assert A <= 1+Q(n-1, k*k)
    if k == 1:
        assert A == n
    if k == 2:
        m = (n+1)//2
        assert A == Q(m*(n+1-m), n)
    a = (L+1)/2
    mu = [Q(1, 1)/a] + [Q(0)]*n
    nu = [Q(0)]*(n+1)
    for j, c in zip(support, coefficients):
        mu[j], nu[j] = max(-c, 0)/a, max(c, 0)/a
    assert sum(mu) == sum(nu) == 1
    assert 1-nu[0] == A*(1-mu[0])
    for r in range(k+1):
        assert sum((v-w)*i**r for i, (v, w) in enumerate(zip(mu, nu))) == 0
    assert L**2 >= prod(Q(n+j+1, n-j) for j in range(k+1))-1
    return A


def hahn(n):
    def choose(x, r):
        return (-1)**r * comb(r-x-1, r) if x < 0 else comb(x, r)

    def diff(m, x):
        return sum((-1)**(m-j) * comb(m, j) * choose(x+j, m)
                   * choose(n-1+m-x-j, m) for j in range(m+1))

    kernel = Q(0)
    ratio = Q(1)
    for l in range(n):
        poly = [diff(l, x) for x in range(n)]
        endpoint = diff(l, -1)
        assert endpoint == comb(n+l, l)
        size = sum(z*z for z in poly)
        assert size == comb(2*l, l)*comb(n+l, 2*l+1)
        for i in range(l):
            assert sum(z * x**i for x, z in enumerate(poly)) == 0
        kernel += Q(endpoint**2, size)
        ratio *= Q(n+l+1, n-l)
        assert kernel == ratio-1


def example():
    # Pauli labels (X mask, Z mask), all length four. The X and Z
    # generators commute, so both checks must have even parity.
    assert 7**7 > 3*2**16
    target = Q(4873, 20000)
    assert 2*(Q(1, 4)-target) == Q(127, 10000)
    u = Q(2, 100)/2-(Q(1, 4)-target)
    assert u*u > Q("0.00001332")
    for q in (Q(0), Q(1, 200), target, Q(1, 4), Q(3, 4)):
        probs = [Q(0)]*4
        for i in range(16):
            for j in range(16):
                r = 2*(i.bit_count()%2) + (j.bit_count()%2)
                w = (i | j).bit_count()
                probs[r] += (1-q)**(4-w)*(q/3)**w
        assert sum(probs) == 1
        assert probs[0] == max(probs) == (1+3*(1-4*q/3)**4)/4
        if q == Q(1, 200):
            assert 1-4*(1-probs[0]) > Q(92, 100)
        if q == target:
            assert Q(".4058") < probs[0] < Q(".4059")



if __name__ == "__main__":
    example()
    for n in range(1, 13):
        for k in range(1, n):
            moment(n, k)
    for n in range(1, 41):
        hahn(n)
    print("All 66 optimal moment comparisons and 820 discrete polynomial cases passed.")
    print("The four-site Pauli example and distance cutoff passed.")
