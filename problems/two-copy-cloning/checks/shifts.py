#!/usr/bin/env python3
"""Two finite witnesses for the four-setting test with paired labels.

All matrix entries are integers after a common scaling. Only the final
Rayleigh inequality matters, so the vector needs no convergence estimate.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def row(n):
    """Return m and the nonzero entries of m times the partial isometry Q."""
    assert n % 2 == 0 and n >= 8
    m = 2029 * 949
    x, t = 2021 * 949, 180 * 949
    y, u = 301 * 2029, 900 * 2029
    assert x*x+t*t == y*y+u*u == m*m
    edges = [(0, 0, x), (0, 3, t), (2, 2, y), (2, 1, u),
             (4, 0, -t), (4, 3, x), (6, 2, u), (6, 1, -y)]
    edges += [(2*j, j, m) for j in range(4, n//2)]
    cells = {}
    for i, j, v in edges:
        assert 0 <= i < n and 0 <= j < n and i % 2 == 0
        for k, b, w in edges:
            if b == j:
                cells[i, k] = cells.get((i, k), 0)+v*w
    assert {k:v for k,v in cells.items() if v} == {(i,i):m*m for i in range(0,n,2)}
    return m, edges


def trial(n, p, q, penalty, iters):
    assert p > 4*q > 0 and penalty in (0,1)
    m, edges = row(n)
    d = p*p-q*q
    k = 2*q*(p+q)
    l = 2*q*q*penalty
    h = k-l
    # Scale the nonconstant part of the test by d*m^2.
    def apply(y):
        z = [[d*m*m*y[i^1][j^1]+h*m*m*((1-i%2)+(1-j%2))*y[i][j]
              for j in range(n)] for i in range(n)]
        for i, r, a in edges:
            for j in range(n):
                z[i][j] += k*m*a*y[r][j]
                z[r][j] += k*m*a*y[i][j]
                z[j][i] += k*m*a*y[j][r]
                z[j][r] += k*m*a*y[j][i]
            for j, b, c in edges:
                z[i][b] += l*a*c*y[r][j]
                z[r][j] += l*a*c*y[i][b]
        return z
    v = [[0]*n for _ in range(n)]
    v[0][0] = 1
    for _ in range(iters):
        v = apply(v)
        maximum = max(abs(x) for r in v for x in r)
        v = [[x*10**14//maximum for x in r] for r in v]
    w = apply(v)
    t = sum(a*b for i,j in zip(v,w,strict=True) for a,b in zip(i,j,strict=True))
    N = sum(a*a for i in v for a in i)
    assert N>0
    excess = Q(t,N*d*m*m)+1+Q(2*k,d)-Q(p,q)
    print('order',n,'penalty',penalty,'s',Q(p,q),'steps',iters)
    print('square sum',N,'scaled evaluation',t)
    print('excess',excess,'scaled floor',excess*10**10//1)
    return excess, v


if __name__ == "__main__":
    for p,q,l,goal in [(32349,6250,1,1157892),(647,125,0,1338560)]:
        excess,_ = trial(64,p,q,l,48)
        assert excess*10**10//1 == goal and excess>Q(1,10000)
    print("Both strict lower bounds passed.")
