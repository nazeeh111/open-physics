#!/usr/bin/env python3
"""Independent rational enclosure of the degree-48 marker optimum at T=256."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

from fractions import Fraction as F
from math import factorial

n, S = 48, 10**340
def ceildiv(x, y):
    return -((-x) // y)

def moment(t):
    q = 1100
    a = p = 1
    for k in range(1, q+1):
        a *= t
        p = k*p + a
    # p / q! is the partial sum for exp(t). The omitted ratios are at most r.
    r = F(t, q+1)
    assert 0 < r < 1
    upper = (p + a*r/(1-r)) / factorial(q)
    e = S*upper.denominator // upper.numerator
    E = ceildiv(S*factorial(q), p)
    assert e <= E <= e+2
    low, high = (S-E)//t, ceildiv(S-e, t)
    out = [(low, high)]
    for j in range(1, 2*n+1):
        low, high = (j*low-E)//t, ceildiv(j*high-e, t)
        out.append((low, high))
    return out

mu = [(a-2*B+c, A-2*b+C) for (a,A),(b,B),(c,C)
      in zip(moment(256), moment(257), moment(258))]

def pivots(d):
    v = d*S
    assert int(v) == v
    v = int(v)
    data = [(a-ceildiv(v,k+1), b-v//(k+1)) for k,(a,b) in enumerate(mu)]
    M = [[data[i+j] for j in range(n+1)] for i in range(n+1)]
    for k in range(n+1):
        q, Q = M[k][k]
        assert q <= Q
        if Q < 0:
            return k
        assert q > 0
        for i in range(k+1,n+1):
            a, A = M[k][i]
            for j in range(i,n+1):
                b, B = M[k][j]
                v = (a*b, a*B, A*b, A*B)
                L, H = min(v), max(v)
                x, X = M[i][j]
                M[i][j] = (x-ceildiv(H, q if H >= 0 else Q),
                           X-L//(Q if L >= 0 else q))
    return n+1

assert pivots(F(35625780,10**108)) == 49
assert pivots(F(35625781,10**108)) == 48

def check(p, a, scale):
    s = [0]*(2*n+1)
    for i, x in enumerate(p):
        for j, y in enumerate(p):
            s[i+j] += x*y
    norm = sum(F(x,k+1) for k,x in enumerate(s))
    lo = sum(min(x*u,x*v) for x,(u,v) in zip(s,mu))
    hi = sum(max(x*u,x*v) for x,(u,v) in zip(s,mu))
    assert a*S*norm < scale*lo <= scale*hi < (a+1)*S*norm

# Integer coefficient vectors for k! L_k^(2)(256 x).
p, q = [1], []
for k in range(n):
    r = [0]*(k+2)
    for i, x in enumerate(p):
        r[i] += (2*k+3)*x
        r[i+1] -= 256*x
    for i, x in enumerate(q):
        r[i] -= k*(k+2)*x
    p, q = r, p
check(p, 47155414, 10**108)
check([0]*n+[1], 24164620, 10**90)
print("All interval checks passed.")
