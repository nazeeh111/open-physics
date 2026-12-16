#!/usr/bin/env python3
"""Rational controls for paired-bond compression and all-lag Gaussian bounds."""
from fractions import Fraction as Q
from itertools import product
from math import prod, comb

def transpose(a):
    return list(map(list,zip(*a)))

def mat(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in transpose(b)] for row in a]

def identity(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]

def inverse(a):
    n = len(a)
    v = [r+s for r,s in zip(a,identity(n))]
    for i in range(n):
        assert v[i][i]
        v[i] = [x/v[i][i] for x in v[i]]
        for j in range(n):
            if i!=j:
                v[j] = [x-v[j][i]*y for x,y in zip(v[j],v[i])]
    return [r[n:] for r in v]

def diag(a):
    n = len(a)
    return [[a[i] if i==j else Q(0) for j in range(n)] for i in range(n)]

def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]

def psd(a):
    if not a:
        return True
    pivot = a[0][0]
    if pivot<0:
        return False
    if pivot==0:
        return not any(a[0]) and psd([r[1:] for r in a[1:]])
    return psd([[a[i][j]-a[i][0]*a[0][j]/pivot for j in range(1,len(a))] for i in range(1,len(a))])

def path():
    checks = neg = 0
    for n in range(2,6):
        for r in product((Q(-3,4),Q(0),Q(2,3)), repeat=n-1):
            R = [[prod(r[min(i,j):max(i,j)],start=Q(1)) for j in range(n)] for i in range(n)]
            D = identity(n)
            for i,w in enumerate(r):
                D[i+1][i] = -w
            prec = mat(mat(transpose(D),diag([Q(1)]+[1/(1-w*w) for w in r])), D)
            assert prec==inverse(R)
            J = [Q(1)]*n
            for i,w in enumerate(r):
                J[i] -= abs(w)/(1+abs(w))
                J[i+1] -= abs(w)/(1+abs(w))
            assert psd(sub(prec,diag(J)))
            if n>2:
                wrong = [row.copy() for row in prec]
                for i in range(1,n-1):
                    wrong[i][i] += 1
                assert mat(wrong,R)!=identity(n)
                neg += 1
            checks += 1
    return checks,neg

def gaussian():
    checks = boundary = trials = negative = 0
    for j in range(24):
        r = Q(j,24)
        a = 1-r*r
        lam = (1-r)/(1+r)
        c = 1-lam/2
        for n in range(2,24):
            q = [comb(n-1,k)*a**k*(r*r)**(n-1-k) for k in range(n)]
            assert sum(q)==1
            xi = [Q(1,k+1) for k in range(n)]
            ex = sum(v*x for v,x in zip(q,xi))
            ex2 = sum(v*x*x for v,x in zip(q,xi))
            assert ex*ex/ex2>=1/(1+(n-1)*a)
            m = min((n-1)*a, r*r/a)
            d = (1+r*r)/(1+r)**2
            exact = lam*(1+r**n)/(1-r**n)
            assert exact<=d<=1 and n/(1+2*m/c)>=exact
            if 2*r<=1:
                assert 2*r*r<=a*c
            if 2*r>=1:
                assert 2*a*d<=c
            boundary += int(2*r==1)
            negative += int(n/(1+4*(n-1)*a)<1)
            checks += 1
            if j==0:
                continue
            # w_k=t_k b_k. All squared data are rational.
            for p in (1,2):
                b = [(k+1)**p for k in range(n)]
                off = sum(v*x*y for v,x,y in zip(q,xi,b))/ex
                b = [u-off for u in b]
                assert sum(v*x*y for v,x,y in zip(q,xi,b))==0
                h2 = a*sum(v*x*y*y for v,x,y in zip(q,xi,b))
                w2 = sum(v*y*y for v,y in zip(q,b))
                T2 = sum(v*y for v,y in zip(q,b))**2
                W2 = w2-T2
                assert 0<h2<=W2 and T2<=m*W2
                trials += 1
    return checks,boundary,trials,negative

if __name__=='__main__':
    print("Path precisions, missed interior subtractions:",*path())
    print("Gaussian degree checks, r=1/2 boundary, centered edge trials, failures of late-lag scalar shortcut:",*gaussian())
