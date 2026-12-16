#!/usr/bin/env python3
"""Tests for Thermal curvature at a geometric sequence of box sizes.

All arithmetic is exact except the separate logarithmic transfer comparisons.
Run with python3 curvature_descent_check.py. No external packages required.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, factorial, log, log1p, prod
from random import Random


def require(value, name):
    if not value:
        raise ArithmeticError(name)


def dispersion():
    """Use rational eigenvalues so the fractional powers need no rounding."""
    cases = 0
    for e in range(2, 10):
        x = [F(1), F(1), F(e-1, e), F(1, 3), F(1, 5), F(0)]
        for n in range(4, 13):
            for d in range(1, n-1):
                W, hot, cold = [sum(t**k for t in x) for k in (n, n-d, n+d)]
                loss = hot*cold-W**2
                pairs = sum((u*v)**(n-d)*(u**d-v**d)**2
                            for u, v in combinations(x, 2))
                require(loss == pairs, "Gibbs pair formula")
                for k in range(3, 6):
                    p = [y**(n-d)/hot for y in x]
                    distinct = factorial(k+1)*sum(prod(q) for q in combinations(p,k+1))
                    require(distinct*(1-x[k]**d)**2 <= (k+1)*loss,
                            "distinct-label tail")
                cases += 1
    return cases


def size_constants():
    cases = 0
    for d in range(1, 40):
        h0 = F(d, 40)
        upper = (1+h0)/(1-h0)*((8/(7+h0))**4 - 1)
        require(upper < 1, "allowed ratio")
        for h in (h0, (1+h0)/2, (3+h0)/4):
            for k in range(1, 10):
                x = 1 + h0*k/63
                b = (x-1)/h
                S = b*sum((1+b)**(3-i)*x**i for i in range(4))
                require((1+b)**4-x**4 == (1-h)*S, "geometric sum")
                require((1+h)*S <= x**4*upper, "coefficient loss")
                cases += 1
    return cases


def transfer_examples():
    # Z(t,s,u,v)=1+M exp(-d t s u v)+2^(t+s+u+v) exp(-c t s u v).
    # The last term has integer multiplicity 2^(s+u+v) in time transfer.
    cases = 0
    for n, M, shift, s in product((17, 22, 43, 79), (1, 27, 10**9),
                                   (0.001, 1, 10), (0.1, 1, 3, 12)):
        d = shift/n**4
        c = s/n**3
        def logZ(t, p):
            terms = [0,log(M)-d*t*p**3, (t+3*p)*log(2)-c*t*p**3]
            top = max(terms)
            return top + log(sum(exp(x-top) for x in terms))
        def H(p):
            return logZ(p,p)-p*max(0,log(2)-c*p**3)
        width = n//2
        eta = logZ(n-width,n)+logZ(n+width,n)-2*logZ(n,n)
        h = width/n
        for m in range(n+1, n+1+width//7):
            x = m/n
            delta = (x-1)/h
            S = delta*sum((1+delta)**(3-j)*x**j for j in range(4))
            lower = x**4*H(n) - ((1+h)*H(n)+eta)*S
            require(H(m) >= lower-1e-9, "one-step comparison")
            cases += 1
    return cases


def det(A):
    """Fraction-free elimination on a positive definite integer matrix."""
    M = [r.copy() for r in A]
    last = 1
    for j in range(len(M)):
        pivot = M[j][j]
        require(pivot>0, "positive principal minor")
        for i in range(j+1,len(M)):
            for k in range(j+1,len(M)):
                u, r = divmod(M[i][k]*pivot-M[i][j]*M[j][k],last)
                require(not r, "exact division")
                M[i][k] = u
        last = pivot
    return last


def compression():
    # All 64 positive edges, including parallel copies in the period-two grid.
    edges = [(i, i ^ (1<<d)) for i in range(16) for d in range(4)]
    rand = Random(148)
    cases = 0
    for mass_squared in (1, 3):
        def matrix(U, missing):
            n = len(U)
            A = [[mass_squared*int(i==j) for i in range(n)] for j in range(n)]
            for k, (x,y) in enumerate(edges):
                if k not in missing:
                    if x in U:
                        A[U[x]][U[x]]+=1
                    if y in U:
                        A[U[y]][U[y]]+=1
                    if x in U and y in U:
                        A[U[x]][U[y]]-=1
                        A[U[y]][U[x]]-=1
            return A
        full = det(matrix({i:i for i in range(16)}, set()))
        require(full == prod((mass_squared+4*j)**comb(4,j) for j in range(5)),
                "periodic Fourier determinant")
        for size in range(17):
            for _ in range(5):
                U = {v:j for j,v in enumerate(rand.sample(range(16),size))}
                missing = {k for k,(i,j) in enumerate(edges)
                           if ((i in U) != (j in U)) or rand.randrange(8)==0}
                compressed = det(matrix(U,set()))
                opened = det(matrix(U,missing))
                require(compressed**16 >= full**size, "Dirichlet compression")
                m = len(missing)
                require(opened*(mass_squared+2)**m >= compressed*mass_squared**m,
                        "rank-one edge estimate")
                cases += 1
    return cases


def walk():
    origin = (0,0,0,0)
    states = {origin:1}
    for k in range(1,9):
        new = {}
        for x,m in states.items():
            new[x] = new.get(x,0)+8*m
            for j,a in product(range(4),(-1,1)):
                y = x[:j]+(x[j]+a,)+x[j+1:]
                new[y] = new.get(y,0)+m
        states = new
        total = sum(m for x,m in states.items() if all(y%2==0 for y in x))
        spectrum = sum(comb(4,j)*(16-4*j)**k for j in range(5))
        require(16*total==spectrum, "folded return probability")
        require(states[origin] <= total, "image positivity")
    return 8


def crossover():
    cases = 0
    # r=2, h=1/2, sigma=2 and alpha=1/8.
    for j in range(2,25):
        for k in range(2*j+1):
            for x in (F(1,2),F(1),F(3,2)):
                power = 1-x*F(2)**(4*(k-j))/2
                require(power >= F(1,4) if k<=j else power <= -3, "two phases")
                cases += 1
    return cases


if __name__ == "__main__":
    for f in (dispersion, size_constants, transfer_examples, compression,
              walk, crossover):
        print(f.__name__, f())
