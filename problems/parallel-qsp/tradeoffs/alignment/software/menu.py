"""Finite challenges to the menu reductions, independent of project software."""
from itertools import combinations_with_replacement, product
from math import prod
from fractions import Fraction as F
from random import Random

def ok(x):
    if not x: raise ArithmeticError

# Centered lists use integer scaling by N for exact checks.
orders = windows = 0
for n in range(1,9):
    for a in combinations_with_replacement(range(5), n):
        center = [n*z-sum(a) for z in a]
        remaining = list(range(n))
        order = []
        running = 0
        while remaining:
            j = next(i for i in remaining if (center[i] <= 0 if running>0 else center[i] >= 0))
            order.append(j)
            remaining.remove(j)
            running += center[j]
            ok(min(center)<=running<=max(center))
        p = [(11*j+3*a[j]**2)%31 for j in range(n)]
        seq = order*2
        for m in range(n+1):
            vals = []
            for i in range(n):
                packet = seq[i:i+m]
                ok(abs(sum(center[j] for j in packet)) <= 4*n)
                vals.append(sum(p[j] for j in packet))
                windows += 1
            ok(n*max(vals)>=m*sum(p) and sum(vals)==m*sum(p))
        orders += 1
print("centering",orders,"orders",windows,"windows")

tests = 0
for k in range(2,9):
    for a in combinations_with_replacement(range(8),k):
        for t in range(1+a[-1]+a[-2],9):
            ok(2**k * prod(8-x for x in a) > min(2*(8-t)*16**(k-1), (16-t)**k))
            tests+=1
print("two greatest below cutoff",tests,"strict product comparisons")

tests = 0
lists = [tuple(reversed(v)) for j in range(6)
         for v in combinations_with_replacement(range(1,5),j)]
for a,b in product(lists, repeat=2):
    n=len(a)+len(b)+1
    p=a+(0,)*(n-len(a))
    v=(0,)*len(a)+b+(0,)
    for k in range(2,n+1):
        x=sorted(sum(p[i::k]) for i in range(k))
        y=sorted(sum(v[i::k]) for i in range(k))
        ok(x[-1]-x[0]<=max(p) and y[-1]-y[0]<=max(v))
        ok(sum(v)-max(v)<=k*y[-2])
        tests += 1
print("two consecutive sorted lists",tests,"deals")

tests=0
rng=Random(241)
for k in range(2,9):
    for q in range(1,10):
        for w in range(1,k):
            n=k*q+w-1
            for _ in range(12):
                p=[rng.randrange(100) for i in range(n)]
                d=[rng.randrange(5) for i in range(n)]
                a=sorted(range(n), key=lambda j:-p[j])[:k*q]
                a.sort(key=lambda j:-d[j])
                u=max((a[i::k] for i in range(k)),key=lambda row:sum(p[j] for j in row))
                ok(len(u)==q and n*sum(p[j] for j in u)>=q*sum(p))
                ok(sum(d)<=k*sum(d[j] for j in u)+4*(k+w-2))
                tests+=1
print("unequal curvature",tests,"deals")

def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def inertia(A):
    """Symmetric diagonalization by a rational change of basis."""
    s=0
    while A:
        n=len(A)
        pivot=next((i for i in range(n) if A[i][i]),None)
        if pivot is None:
            pair=next(((i,j) for i in range(n) for j in range(i) if A[i][j]),None)
            if pair is None: break
            i,j=pair
            A[i]=[x+y for x,y in zip(A[i],A[j])]
            for row in A: row[i]+=row[j]
            pivot=i
        B=[i for i in range(n) if i!=pivot]
        h=A[pivot][pivot]
        s+=1 if h>0 else -1
        A=[[A[i][j]-A[i][pivot]*A[pivot][j]/h for j in B] for i in B]
    return s

def hermite(c):
    n=len(c)-1
    a=[F(x,c[-1]) for x in reversed(c)]
    ps=[F(n)]
    for m in range(1,2*n+1):
        ps.append(-sum((a[j]*ps[m-j] for j in range(1,min(n,m-1)+1)),F(0))
                  -(m*a[m] if m<=n else 0))
    s=inertia([[ps[i+j] for i in range(n)] for j in range(n)])
    h=inertia([[ps[i+j+1]-ps[i+j+2] for i in range(n)] for j in range(n)])
    return s,h

roots=[[-1,2],[-2,3],[1,2],[-2,1],[1,0,1],[2,2,1]]
tests=0
for t in range(1,5):
    for a in combinations_with_replacement(range(len(roots)),t):
        c=[1]
        for i in a:
            c=multiply(c,roots[i])
        r=len(set(a)&{0,1,2,3})
        inn=len(set(a)&{0,1})
        s,h=hermite(c)
        ok(s==r and (s+h)==2*inn)
        tests+=1
print("Newton and Hermite",tests,"polynomials including repeated and nonreal roots")
