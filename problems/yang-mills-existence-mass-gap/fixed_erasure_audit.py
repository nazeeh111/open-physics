"""Checks of the line-model erasure and common-event arguments."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def matmul(P, R):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*R)] for row in P]


def minorization():
    checks = 0
    for d in (2, 3, 5):
        p = [Q(1,2**(7*n)) for n in range(d)]
        p = [q / sum(p) for q in p]
        r = [Q(1, 2**(n+1)) for n in range(d)]
        xi = [q*v / sum(w*u for w,u in zip(p,r)) for q,v in zip(p,r)]
        P = [[(1-r[i])*(i==j) + r[i]*xi[j] for j in range(d)]
             for i in range(d)]
        assert all(sum(row)==1 for row in P)
        assert all(p[i]*P[i][j] == p[j]*P[j][i]
                   for i,j in product(range(d), repeat=2))
        M = [[int(i==j) for i in range(d)] for j in range(d)]
        for t in range(1,14):
            M = matmul(P,M)
            for i in range(d):
                assert M[i][0] >= xi[0]*p[0]*(1-(1-r[i])**t)
                checks += 1
        for k in range(1,d):
            q = sum(p[k:])
            dep = sum(p[i]*P[i][j] for i in range(k,d) for j in range(k))
            assert 2*dep <= 2*q*r[k]
    return checks


def erasure():
    # Nonuniform segment bits and independent fixed-rate erasures.
    X = list(product((0,1), repeat=3))
    p = (Q(1,7),Q(3,5),Q(2,3))
    delta = Q(2,9)
    measure = {x: prod(v if b else 1-v for b,v in zip(x,p)) for x in X}
    groups = {}
    for mask in X:
        key = lambda x: tuple(u for u,v in zip(x,mask) if not v)
        cells = [[x for x in X if key(x) == y] for y in set(map(key,X))]
        groups[mask] = (delta**sum(mask)*(1-delta)**(3-sum(mask)),
                        [(c, sum(measure[x] for x in c)) for c in cells])
    sharp = 0
    for event in range(1,255):
        f = {x: (event >> j) & 1 for j,x in enumerate(X)}
        mu = sum(measure[x]*f[x] for x in X)
        err = mu - sum(w*sum(sum(measure[x]*f[x] for x in c)**2 / mass
                             for c,mass in cells) for w,cells in groups.values())
        assert err >= delta*mu*(1-mu)
        sharp += err == delta*mu*(1-mu)
    assert sharp == 6
    return sharp


print(minorization(),"minorization checks, 254 erasure tests,",erasure(),"sharp")
