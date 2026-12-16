"""Exact four-point character and sign-pattern checks including collars."""
from itertools import product
from math import prod


def exercise(m):
    # i^x is a character of the spatial shift. All real and imaginary parts
    # are integers smaller than 2^53. The outermost states are collars.
    chi = 1j
    rows = [[9, 9, 1, 1], [9, 1, 1, 9]]
    for row in rows:
        assert all(row[(j+1) % 4]+row[(j-1) % 4] >= row[j] for j in range(4))
        # Squared conditional row norm on the one-dimensional i sector.
        norm2 = sum(row)**2
        value = sum(p * chi**j for j, p in enumerate(row))
        assert 9*(value*value.conjugate()).real <= 7*norm2

    def mass(x):
        return prod(rows[j%2][(x[j+1]-x[j]) % 4] for j in range(m-1))

    def term(x, j, shift=0):
        if j == 0 or j == m-2:
            return 0
        d = (x[j+1]-x[j]+shift) % 4
        return chi**x[j] * ((j+1)*(d+1)+chi*d*d)

    def function(x):
        return sum(term(x, j) for j in range(m-1))

    def change(x, j, sign, suffix):
        return tuple((v+sign*(k == j or (k>j and suffix))) % 4 for k, v in enumerate(x))

    cases = wrong = 0
    patterns = set()
    for x in product(range(4), repeat=m):
        sign = []
        tilted = []
        for j in range(m-1):
            row = rows[j%2]
            d = x[j+1]-x[j]
            a = 1 if row[(d+1) % 4] >= row[(d-1) % 4] else -1
            sign.append(a)
            h = term(x, j, a)
            tilted.append(h if a == 1 else (1+chi)*term(x, j)-chi*h)
        total = 0
        for i in range(1, m-1):
            a, b = sign[i-1], sign[i]
            patterns.add((a,b))
            identity = tilted[i-1]-term(x,i-1)+chi*term(x,i)-tilted[i]
            y = change(x,i,a,a==b)
            z = change(x,i+1,a,True) if a==b else x
            assert all(u==v for j,(u,v) in enumerate(zip(y,z)) if j != i)
            diff = function(y)-function(z)
            assert identity == (diff if a == 1 else -chi*diff)
            assert 4*min(mass(y), mass(z)) >= mass(x)
            wrong += (a == -1 and identity != diff)
            cases += 1
            total += identity
        assert total == (chi-1)*function(x)
    assert len(patterns)==4 and wrong
    return cases, wrong


if __name__ == '__main__':
    # Two rows each with neighbor sum at least the original value,
    # whose pointwise product fails the same condition.
    assert 9+9 < 9*9
    print("sign-pattern identities, missing factors rejected",
          *map(sum,zip(*(exercise(m) for m in (4,5)))))
