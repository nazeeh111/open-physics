#!/usr/bin/env python3
"""Independent Fourier numerical test of the full normal-slice Hessian."""
import cmath
from itertools import product
from math import pi


def transpose(v):
    return list(map(list, zip(*v)))


def dot(A, B):
    return [[sum(u*v for u, v in zip(row, col)) for col in transpose(B)]
            for row in A]


def star(A):
    return [[x.conjugate() for x in row] for row in transpose(A)]


def trace(A):
    return sum(A[i][i] for i in range(3))


def inv(A):
    def cofactor(i, j):
        a, b = [k for k in range(3) if k != i]
        c, d = [k for k in range(3) if k != j]
        return (-1)**(i+j) * (A[a][c]*A[b][d]-A[b][c]*A[a][d])
    det = sum(A[0][i]*cofactor(0,i) for i in range(3))
    assert abs(det.imag)<1e-9 and det.real>0
    return [[cofactor(j,i)/det for j in range(3)] for i in range(3)]


def test(n, z):
    c = 1-2*z
    s = 2*(z*(1-z))**0.5
    ident = [[1,0,0],[0,1,0],[0,0,1]]
    rotations = ([[1,0,0],[0,c,-s],[0,s,c]],
                 [[c,0,s],[0,1,0],[-s,0,c]], ident, ident)
    zero = [[0]*3 for _ in range(3)]
    cross_to_x = ([[0,0,0],[0,0,1],[0,-1,0]],
                  [[0,0,1],[0,0,0],[-1,0,0]], zero, zero)
    # second X=-j: v cross (-j)=(v_z,0,-v_x).
    hs = tr = worst = 0.0
    for freq in product(range(n),repeat=4):
        D, B = [], []
        for f, R, C in zip(freq,rotations,cross_to_x):
            w = cmath.exp(2j*pi*f/n)
            for sign in (-1,1):
                Y=[[u+sign*w*v for u,v in zip(a,b)] for a,b in zip(ident,R)]
                if sign == -1:
                    D.extend(Y)
                else:
                    B.extend(dot(C,Y))
        L=dot(star(D),D)
        M=inv(L)
        K=dot(star(D),B)
        assert max(abs(x-y) for r,s1 in zip(K,star(K))
                   for x,y in zip(r,s1))<1e-10
        T=dot(M,K)
        sq=2*trace(dot(M,dot(star(B),B)))-trace(dot(T,T))
        assert abs(sq.imag)<1e-8 and sq.real>=-1e-9
        assert sq.real<=16*trace(M).real+1e-9
        hs+=sq.real
        tr+=trace(M).real
        worst=max(worst,sq.real/trace(M).real)
    ratio = 2+hs/(2*n**4)-4/z
    upper = 2+8*tr/n**4-4/z
    print(n,z,hs/n**4,ratio,upper,worst)
    assert ratio<=upper<0


if __name__=="__main__":
    for z in (0.1, 0.04, 0.01):
        test(5,z)
