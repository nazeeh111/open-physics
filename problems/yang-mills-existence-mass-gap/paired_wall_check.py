"""Exact asymmetric observation and nonuniform wall-chain tests."""
from fractions import Fraction as F
from itertools import product
from math import prod


def bilinear(a, mat, b):
    return sum(ai * sum(xj*bj for xj, bj in zip(xrow, b)) for ai, xrow in zip(a, mat))


def chains():
    count = 0
    for k in range(1, 6):
        for r in product((F(1, 3), F(2, 3), F(7, 8)), repeat=k):
            gram = [[F(prod(r[min(i,j):max(i,j)])) for j in range(k+1)] for i in range(k+1)]
            e = [F(1, 2)] + [F(1)]*(k-1) + [F(1, 2)]
            w = [v*(-1)**i for i, v in enumerate(e)]
            u = sum((1-x)/(1+x) for x in r)
            assert bilinear(w, gram, w) <= u
            assert bilinear(e, gram, e)*(1+u) >= k*k
            v = [F((-1)**i*(2*i+1), 3) for i in range(k+1)]
            prec = v[0]**2+sum((v[i+1]-x*v[i])**2/(1-x*x) for i,x in enumerate(r))
            alt = (v[0]**2+v[-1]**2)/2
            for i,x in enumerate(r):
                t = (1-x)/(1+x)
                alt += ((v[i]-v[i+1])**2/t+(v[i]+v[i+1])**2*t)/4
            assert prec == alt
            count += 1
    print("Nonuniform chain controls:", count)


def squares():
    count = 0
    for v, eta, u, w in product(range(1, 9), range(1, 6), range(-4, 5), range(-3, 4)):
        eta = F(eta, 7)
        v = F(v, 8)
        assert w*w/v+u*u/eta-(u+w)**2/(v+eta) == (eta*w-v*u)**2/(eta*v*(v+eta))
        count += 1
    print("Deficit identities:", count)


if __name__ == "__main__":
    chains()
    squares()
