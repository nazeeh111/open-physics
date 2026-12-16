#!/usr/bin/env python3
"""Finite checks for wilson-zeros.tex, using integer and rational arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def add(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def scale(c, a):
    return [c * x for x in a]


def mul(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return v


def derivative(a):
    return [i*x for i, x in enumerate(a) if i]


def graph(L):
    def move(x, j):
        return tuple((a+(i == j)) % L for i, a in enumerate(x))
    origin = (0, 0, 0)
    fixed = (origin, move(origin, 0))
    edges = [(x, move(x,j)) for x in product(range(L),repeat=3)
             for j in range(3)]
    assert edges[0] == fixed
    # Every nonempty support has a translated, rotated edge at fixed.
    checked = 0
    for size in range(3):
        for other in combinations(edges[1:],size):
            vertices = fixed + sum(other, ())
            assert 1 in Counter(vertices).values()
            checked += 1
    # Count length-four cycles including this edge independently.
    adjacency = {}
    for x,y in edges:
        adjacency.setdefault(x,set()).add(y)
        adjacency.setdefault(y,set()).add(x)
    cycles = [(x,y) for x in adjacency[fixed[1]]-{origin}
              for y in (adjacency[x] & adjacency[origin])-{fixed[1]}]
    assert len(cycles) == (5 if L == 4 else 4)
    return checked, len(cycles)


def powers():
    count = 0
    for i, j, k in product((0,1,2,3,4,5),repeat=3):
        w = [2**22, i, j, k]
        p = [Q(x,sum(w)) for x in w]
        P = sum(x*x for x in p)
        assert p[0] >= P and 0 <= 1/P-1 < Q(1,2**16)
        for b in (2,3,4):
            assert sum(x**b for x in p) >= P**4
        # Three changes of length cost at most 64 u. Bound u by 1/P-1.
        # A doubled Gibbs tail is bounded by the square of its old value.
        d = 1/P - 1
        assert 64*d < 1 and 64*d/(1-64*d) <= 128*d
        assert sum((x/p[0])**2 for x in p[1:]) <= (1/p[0]-1)**2
        assert 2*(128*d)**2 == 2**15*d*d
        count += 1
    return count


def order():
    cases = 0
    for g in range(1,7):
        r = g+1
        counts = Counter()
        for perm in permutations(range(r)):
            lengths, used = [], set()
            for a in range(r):
                if a in used:
                    continue
                j, length = a, 0
                while j not in used:
                    used.add(j)
                    length += 1
                    j = perm[j]
                lengths.append(length)
            counts[tuple(sorted(lengths))] += (-1)**(r-len(lengths))
        for n in (2,3,4,7):
            coeffs = [a**n for a in range(1,g+3)]
            total = [0]
            # Toy eigenvalues 1 and a z^4. Polynomial variable w=z^(4n).
            for lengths, signed in counts.items():
                term = [signed]
                for k in lengths:
                    term = mul(term,[1]+[0]*(k-1)+[sum(a**k for a in coeffs)])
                total = add(total,term)
            assert total[:g] == [0]*g
            for j in (g,g+1):
                assert total[j] == factorial(r)*sum(prod(c) for c in combinations(coeffs,j))
                assert total[j] > 0
            cases += 1
    return cases


def poles():
    # Distinct locations, multiplicities, exact cancellation at common roots.
    def factors(counts):
        p = [1]
        for j,k in enumerate(counts):
            for _ in range(k):
                p = mul(p,[j+1,1])
        return p
    cases = 0
    for a in product(range(1,4),repeat=3):
        for b in ((2,2,2),(3,2,4),(2,4,6),(4,4,5)):
            residues = [2*x-y for x,y in zip(a,b)]
            distinct = [int(x != 0) for x in residues]
            A,B,P = factors(a),factors(b),factors(distinct)
            cleared = mul(P,add(scale(2,mul(derivative(A),B)),
                                scale(-1,mul(A,derivative(B)))))
            partial = [0]
            for j,v in enumerate(residues):
                if v:
                    d = distinct[:]
                    d[j] = 0
                    partial = add(partial,scale(v,factors(d)))
            expected = mul(mul(A,B),partial)
            length = max(len(cleared),len(expected))
            assert add(cleared,[0]*length) == add(expected,[0]*length)
            assert len(P)-1 == sum(distinct)
            cases += 1
    return cases


def mobius():
    def F(x):
        return Q(3*x+3,4*x+6)
    assert F(-1) == 0 and F(-3) == 1
    assert 4*Q(-3,2)+6 == 0 and F(0) == Q(1,2)
    for k in range(101):
        x = Q(k,100)
        assert F(x)-F(0) == x/(4*x+6)
        assert x <= 10*(F(x)-F(0))
    # Since pi>3, exp(3*pi/5)>exp(9/5)>6.
    assert sum(Q(9,5)**k/factorial(k) for k in range(10)) > 6
    # exp(2)<8 by truncation and a geometric upper bound on its tail.
    assert sum(Q(2**k,factorial(k)) for k in range(6))+Q(2**6,factorial(6))/(1-Q(2,7)) < 8
    r = Q(1,6)
    assert 8*(r*r+r/(1-r))/(1-r*r) < 2
    assert 16*r*8+Q(1,2) < 25
    for h in [Q(i,100) for i in range(1,26)]:
        assert (1-h)**2+(h/2)**2 < (1-h/2)**2
    return 101


def ring():
    # y=exp(2 c z), 2 P_m(y)=(1+y)^m+(1-y)^m with m=4n.
    def P(m):
        return [comb(m,j) if j%2 == 0 else 0 for j in range(m+1)]
    cases = 0
    for n in (2,3,4,5,8,12,16,32,64):
        m = 4*n
        a = P(m)
        b = P(2*m)
        q = [(-1)**(j//2)*comb(m,j//2) if j%2 == 0 else 0
             for j in range(2*m+1)]
        assert add(scale(2,mul(a,a)),scale(-1,b)) == q
        assert sum(a) == 2**(m-1)
        r = Q(n-1,n+1)**m
        if n >= 8:
            assert Q(1,4000) < r < Q(1,2500)
        assert (1+r)**2/(1+r*r) > 1
        cases += 1
    return cases


if __name__ == "__main__":
    print("Small supports and four-cycles", graph(4), graph(5))
    print("Thermal comparisons", powers())
    print("Signed order polynomials", order())
    print("Pole-clearing identities", poles())
    print("Mobius and covering constants", mobius())
    print("Ring polynomials", ring())
    print("Exact finite checks passed.")
