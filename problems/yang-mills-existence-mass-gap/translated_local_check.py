#!/usr/bin/env python3
"""Finite cyclic path checks on translation of additive observables."""
from fractions import Fraction as F
from itertools import product


def check(n, m):
    row = [n + 1 - min(j, n-j) for j in range(n)]
    ratio = max(F(row[(j+1) % n], row[j]) for j in range(n))

    def prob(x):
        q = 1
        for a, b in zip(x, x[1:]):
            q *= row[(a-b) % n]
        return q

    def shift(x, i):
        return x[:i] + ((x[i]+1) % n,) + x[i+1:]

    # One nonzero translation character, terms depending on both nodes.
    def fun(x):
        return sum((1 + i)*(-1)**a * (1 + (a + b) % 2 + (a-b) % n)
                   for i, (a, b) in enumerate(zip(x, x[1:])))

    cases = missed = 0
    for x in product(range(n), repeat=m):
        z = fun(x)
        assert fun(tuple((j+1) % n for j in x)) == -z
        a = 0
        b = 0
        for i in range(m):
            y = shift(x, i)
            assert prob(y) <= prob(x) * ratio**2
            a += fun(y)-z
            if i+1<m:
                b += fun(shift(y, i+1)) - fun(y) - fun(shift(x, i+1)) + z
        assert a+b == -2*z
        missed += int(a != -2*z)
        cases += 1
    # For Z/2 the odd sector on one edge consists only of node sums.
    assert (missed == 0) == (n == 2)
    return cases, missed


def collars():
    # Unrevealed collar at the left end. Given the node it is
    # independent of the inner bridge variable.
    result = 0
    for a, b in product((1, 2, 5, 13), repeat=2):
        for outside in (0, 1):
            law = {(x, z): (a if x == outside else 1)*(b if x == z else 1)
                   for x, z in product((0, 1), repeat=2)}
            den = sum(law.values())
            f = lambda x, z: (-1)**x*(3+z)
            cond = {x: F(sum(law[x, z]*f(x, z) for z in (0, 1)),
                         sum(law[x, z] for z in (0, 1))) for x in (0, 1)}
            mean = F(sum(f(x,z)*p for (x,z),p in law.items()), den)
            vv = sum(p*(cond[x]-mean)**2 for (x,z),p in law.items())
            whole = sum(p*(f(x,z)-mean)**2 for (x,z),p in law.items())
            diff = sum(p*(cond[1-x]-cond[x])**2 for (x,z),p in law.items())
            assert diff <= 2*(1+a)*vv <= 2*(1+a)*whole
            result += 1
    return result


if __name__ == "__main__":
    print("Exact path identities, omitted cross-term failures, collars:",
          *map(sum, zip(*(check(n, m) for n in (2,4) for m in (2,3,4,5)))), collars())
