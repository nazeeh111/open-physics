#!/usr/bin/env python3
"""Local collinear test. Only the search uses approximate arithmetic.

Run with no arguments for ordered equal masses through N=16 and three
asymmetric lists. Or pass positive rationals as separate arguments.
An inconclusive certificate gives no conclusion about any orbit.
"""
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import atan2, cos, floor, sin, sqrt


def newton(m):
    """Minimize I/2+U in one chamber. Decimal search only."""
    with localcontext() as ctx:
        ctx.prec = 72
        w = [D(x.numerator)/x.denominator for x in m]
        n = len(w)
        x = [(D(2*i+1-n)/n)*sum(w)**(D(1)/3) for i in range(n)]

        def residual(y):
            return [y[i]-sum(w[j]*(1 if j<i else -1)/(y[i]-y[j])**2
                            for j in range(n) if i!=j) for i in range(n)]

        for _ in range(100):
            r = residual(x)
            if max(map(abs,r)) < D('1e-39'):
                return list(map(Q,x))
            a = [[-2*w[j]/abs(x[i]-x[j])**3 if i!=j else D(0)
                  for j in range(n)] for i in range(n)]
            for j,row in enumerate(a):
                row[j] = 1-sum(row)
                row.append(r[j])
            for k in range(n):
                div = a[k][k]
                a[k] = [v/div for v in a[k]]
                for i in range(n):
                    if i!=k:
                        a[i] = [b-a[i][k]*c for b,c in zip(a[i],a[k])]
            step = D(1)
            while step>D('1e-30'):
                y = [v-step*row[-1] for v,row in zip(x,a)]
                if all(l<h for l,h in zip(y,y[1:])) and (
                        max(map(abs,residual(y))) < max(map(abs,r))):
                    x = y
                    break
                step /= 2
            else:
                raise ValueError("No decreasing Newton step")
    raise ValueError("No trial centers found")


def spectrum(a,m):
    """Candidate centers by ordinary Jacobi rotations."""
    n = len(m)
    b = [[float(a[i][j])*sqrt(float(m[i]/m[j])) for j in range(n)]
         for i in range(n)]
    for _ in range(32):
        for i in range(n):
            for j in range(i):
                d = b[i][j]
                if abs(d)<1e-12:
                    continue
                p,q = b[i][i],b[j][j]
                t = atan2(2*d,p-q)/2
                c,s = cos(t),sin(t)
                b[i][i],b[j][j] = c*c*p+s*s*q+2*c*s*d, s*s*p+c*c*q-2*c*s*d
                b[i][j] = b[j][i] = 0.0
                for k in range(n):
                    if k!=i and k!=j:
                        x,y = b[i][k],b[j][k]
                        b[i][k] = b[k][i] = c*x+s*y
                        b[j][k] = b[k][j] = c*y-s*x
    return sorted(Q(floor(b[i][i]*10000+.5),10000) for i in range(n))


def det_sign(a):
    """Fraction-free elimination with row permutations on integer data."""
    sign,previous = 1,1
    n = len(a)
    for k in range(n-1):
        i = next((i for i in range(k,n) if a[i][k]),None)
        if i is None:
            return 0
        if i!=k:
            a[k],a[i] = a[i],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                t = pivot*a[i][j]-a[i][k]*a[k][j]
                a[i][j],r = divmod(t,previous)
                assert r==0
        previous = pivot
    return sign*((a[-1][-1]>0)-(a[-1][-1]<0))


def check(m):
    n = len(m)
    assert n>=2 and min(m)>0
    x = newton(m)
    assert len(x)==n and all(a<b for a,b in zip(x,x[1:]))
    tol = Q(1,10**24)
    r = [x[i]-sum(m[j]*(1 if j<i else -1)/(x[i]-x[j])**2
                    for j in range(n) if j!=i) for i in range(n)]
    assert sum(u*v*v for u,v in zip(m,r)) < min(m)*tol**2
    bound = Q(1,10**12)
    G = 10**30
    mat = [[Q(0) for _ in m] for _ in m]
    for i in range(n):
        for j in range(i):
            d = x[i]-x[j]
            assert d>2*tol
            k = Q(floor(G/d**3),G)
            assert (k-(d+2*tol)**(-3))*sum(m)<bound
            assert ((d-2*tol)**(-3)-k)*sum(m)<bound
            mat[i][j],mat[j][i] = -k*m[j],-k*m[i]
            mat[i][i] += k*m[j]
            mat[j][j] += k*m[i]
    centers = spectrum(mat,m)
    eps = Q(1,1000)
    def sign(t):
        # Row denominators are positive so clearing them preserves signs.
        from math import lcm
        rows = []
        for i,row in enumerate(mat):
            a = [x-t*int(i==j) for j,x in enumerate(row)]
            den = lcm(*(b.denominator for b in a))
            rows.append([b.numerator*(den//b.denominator) for b in a])
        return det_sign(rows)
    assert len(centers)==n
    for x0 in centers:
        assert sign(x0-eps)*sign(x0+eps)==-1
    margin = min(b-a-2*(eps+bound) for a,b in zip(centers,centers[1:]))
    assert margin>Q(1,3)
    assert abs(centers[0])<eps+bound and abs(centers[1]-1)<eps+bound
    print(f"N={n:2d}   min spacing > {floor(1000*margin)/1000:.3f}   "
          f"lambda_max in {centers[-1]} +/- 0.001000000001",flush=True)
    return centers


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("masses",nargs="*",type=Q)
    args = parser.parse_args()
    if args.masses:
        check(args.masses)
    else:
        for n in range(2,17):
            check([Q(1)]*n)
        for row in [[1,2,3,4,5], [5,3,7,1,2,4], [1,3,2,5,2,3,1]]:
            print("Ordered masses",row)
            check(list(map(Q,row)))
    print("PASS bracket counts and sufficient separation test")
