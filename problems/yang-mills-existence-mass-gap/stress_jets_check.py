#!/usr/bin/env python3
"""Exact finite checks for stress-jets.tex. No Wilson ensemble is sampled."""
from fractions import Fraction as Q
from math import factorial
from itertools import product


def check(value, name):
    if not value:
        raise AssertionError(name)


def poly(N, extra):
    c = [1]
    for k in range(1,N+1):
        for _ in range(k+extra):
            c = [2**k * a - b for a,b in zip(c+[0],[0]+c)]
    return c


def moment(c, k, ell):
    return sum(a * 2**(k*j) * j**ell for j,a in enumerate(c))


def polynomial_tests():
    count = 0
    for N in range(1,13):
        P = poly(N,1)
        wrong = poly(N,0)
        check(sum(P)>0 and 2*(len(P)-1)==N*(N+3), 'atom or moment count')
        for k in range(1,N+1):
            for ell in range(k+1):
                check(moment(P,k,ell)==0, 'power-log moment')
                count += 1
            check(moment(wrong,k,k) != 0, 'lost zero multiplicity undetected')
    return count


def bareiss(mat):
    mat = [row[:] for row in mat]
    n = len(mat)
    old = sign = 1
    for i in range(n-1):
        if mat[i][i] == 0:
            r = next((j for j in range(i+1,n) if mat[j][i]),None)
            if r is None:
                return 0
            mat[i],mat[r] = mat[r],mat[i]
            sign *= -1
        pivot = mat[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                a = pivot*mat[j][k] - mat[j][i]*mat[i][k]
                check(a % old == 0,'nonintegral elimination')
                mat[j][k] = a // old
        old = pivot
    return mat[-1][-1]*sign


def jacobian_tests():
    for N in range(1,8):
        pairs = [(k,l) for k in range(1,N+1) for l in range(k+1)]
        # Derivative span after triangular basis change. At s_i=2^i divide
        # each row by its nonzero factor log(2)^l to obtain integers.
        M = [[2**(i*(k-1)) * i**l for i in range(len(pairs))] for k,l in pairs]
        check(bareiss(M) != 0,'singular Jacobian')
        for row in M:
            row[-1] = row[0]
        check(bareiss(M)==0,'repeated node undetected')


def pairings(v):
    if not v:
        yield ()
    else:
        for j in range(1,len(v)):
            for rest in pairings(v[1:j]+v[j+1:]):
                yield ((v[0],v[j]),)+rest


def connected(edges, size):
    reach = {0}
    for _ in range(size):
        for i,j in edges:
            if i in reach or j in reach:
                reach.update((i,j))
    return len(reach)==size


def shear_tests():
    for k in range(1,5):
        pairs = tuple(pairings(tuple(range(2*k))))
        n = sum(connected(a+b,2*k) for a,b in product(pairs,repeat=2))
        check(n==factorial(2*k-1),'connected matching count')
        check(n * Q(-1,3)**(2*k) * Q(8,4)**k * Q(1,16)**k>0,'leading shear sign')


def normalizations():
    for q in product(range(3),repeat=4):
        u = sum(x*x for x in q)
        B = [[q[i]*q[j]-int(i==j)*u for j in range(4)] for i in range(4)]
        tr = sum(Q(B[i][i]*B[j][j]+B[i][j]**2,2) - Q(B[i][j]**2,3)
                 for i,j in product(range(4),repeat=2))
        check(tr==5*u*u,'projector contraction')
    beta = Q(1) / (Q(7,2)*Q(9,2))
    check(factorial(9)*beta/4==5760,'curl coefficient')
    check(Q(4**4 * factorial(3),8*16*4)==3,'trace coefficient')


if __name__ == '__main__':
    print('PASS:',polynomial_tests(),'power-log cancellations and lost-zero controls')
    jacobian_tests()
    shear_tests()
    normalizations()
    print('PASS: Jacobians through N=7 including repeated-node controls')
    print('PASS: connected shear matchings through arity eight')
    print('PASS: 81 tensor contractions and both spectral normalizations')
