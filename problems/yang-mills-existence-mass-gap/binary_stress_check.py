#!/usr/bin/env python3
"""Exact finite controls for A binary momentum-density test.

The checks use rational arithmetic and integers. They test identities,
not a continuum limit, a shell hypothesis, or a Yang--Mills mass bound.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from random import Random


def qmul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def star(p):
    a, b, c, d = p
    return (a, -b, -c, -d)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def directions(k):
    return tuple(1 if j == k else 0 for j in range(4))


def step(x, a, u):
    return tuple(s + u*t for s, t in zip(x, directions(a)))


def clovers(edge):
    out = {}
    zero = (0,)*4
    for a, b in combinations(range(4), 2):
        total = [0, 0, 0]
        for e, d in product((-1, 1), repeat=2):
            v = step(zero, a, e)
            w = step(v, b, d)
            x = step(zero, b, d)
            p = qmul(qmul(edge(zero, v), edge(v, w)),
                     qmul(edge(w, x), edge(x, zero)))
            for j, c in enumerate(p[1:]):
                total[j] += e*d*c
        out[a, b] = tuple(total)
        out[b, a] = tuple(-v for v in total)
    return out


def yform(z):
    return dot(z[0, 2], z[1, 2]) + dot(z[0, 3], z[1, 3])


def group():
    # Hurwitz units represented as integers twice their SU(2) value.
    units = list(product((-1, 1), repeat=4))
    units += [tuple(s*x for x in directions(i))
              for i in range(4) for s in (-2, 2)]
    assert all(dot(u, u) == 4 for u in units)
    assert any(qmul(u, v) != qmul(v, u) for u in units for v in units)
    rng = Random(17229)
    zero = (0,)*4
    edges = set()
    for a, b in ((0, 2), (1, 2), (0, 3), (1, 3)):
        for e, d in product((-1, 1), repeat=2):
            u = step(zero, a, e)
            w = step(u, b, d)
            v = step(zero, b, d)
            edges.update(tuple(sorted(pair)) for pair in
                         ((zero, u), (u, w), (v, w), (zero, v)))
    assert len(edges) == 40
    nonzero = 0
    signed = 0
    for trial in range(4):
        field = {}

        def edge(x, y):
            key = tuple(sorted((x, y)))
            if key not in field:
                field[key] = rng.choice(units)
            q = field[key]
            return q if x < y else star(q)

        z = clovers(edge)
        nonzero += yform(z) != 0
        gauges = {x: rng.choice(units) for x in sorted({p for pair in field for p in pair})}

        def changed(x, y):
            return qmul(qmul(gauges[x], edge(x, y)), star(gauges[y]))

        # Each transformed link has acquired two factors of 2.
        zg = clovers(changed)
        assert yform(zg) == (2**16)*yform(z)
        for perm, signs in product(permutations(range(4)), product((-1, 1), repeat=4)):
            def turn(x):
                v = [0]*4
                for i in range(4):
                    v[perm[i]] = signs[i]*x[i]
                return tuple(v)

            zt = clovers(lambda x, y: edge(turn(x), turn(y)))
            for a, b in combinations(range(4), 2):
                assert zt[a, b] == tuple(signs[a]*signs[b]*c
                                         for c in z[perm[a], perm[b]])
            if perm[:2] == (0, 1):
                assert yform(zt) == signs[0]*signs[1]*yform(z)
                signed += 1
    assert nonzero >= 2
    # Enumerate all components of the spatial character projector.
    pairs = list(combinations(range(4), 2))
    cols = list(combinations_with_replacement(pairs, 2))
    assert len(cols) == 21
    survives = []
    for a, b in cols:
        if all(s[a[0]]*s[a[1]]*s[b[0]]*s[b[1]] == s[1]
               for p in product((-1, 1), repeat=3) for s in [(1,)+p]):
            survives.append((a, b))
    assert survives == [((0, 2), (1, 2)), ((0, 3), (1, 3))]
    def swap(pair):
        return tuple((a, 5-b) for a, b in pair)
    assert swap(survives[0]) == survives[1]
    assert swap(survives[1]) == survives[0]
    print(f"SU(2) clover: 40 links, {4*24*16} signed-axis tests, "
          f"{signed} scalar signs, {nonzero} nonzero configurations, 21 -> 2 -> 1")


def spare():
    # Conditional rank variable on [0,1], with tilted density
    # 1+c(2u-1). The two parameters may depend on a shared exterior.
    def mass(c, a, b):
        return (1-c)*(b-a) + c*(b*b-a*a)

    def means(c, q):
        return (mass(c, 0, q), mass(c, q, 1))

    states = [(F(c, 5), F(k, 6)) for c in range(-4, 5) for k in range(7)]
    count = 0
    overlap_fails = 0
    for (a, x), (b, y) in product(states, repeat=2):
        pa, na = means(a, x)
        pb, nb = means(b, y)
        assert pa+na == pb+nb == 1
        disag = pa*nb + pb*na
        assert 1-2*disag == (2*pa-1)*(2*pb-1)
        count += 1
        if a == b and x == y and 0 < x < 1:
            # Reusing the same variable changes the pairing to one.
            assert (2*pa-1)**2 < 1
            overlap_fails += 1
    print(f"Conditional threshold: {count} disjoint pairs, "
          f"{overlap_fails} overlap counterchecks")


def transfer():
    # Cyclic two-state chain with T eigenvalues 7, 3. An asymmetric
    # mark distinguishes the two powers in the transfer orientation.
    N = 14
    lag = list(range(-3, 6))
    def t(a, b):
        return 5 if a == b else 2
    def f(a, b, c):
        return 3*a - 7*b + 5*c + 2*a*b + c*b - 1
    direct = {s: 0 for s in lag}
    total = 0
    for x in product((0, 1), repeat=N):
        w = 1
        for j in range(N):
            w *= t(x[j-1], x[j])
        total += w
        u = f(x[-2], x[-3], x[-4])
        for s in lag:
            direct[s] += w*u*f(x[2+s], x[3+s], x[4+s])
    assert total == 7**N + 3**N
    D = [[sum(t(a, b)*t(b, c)*f(a, b, c) for b in (0, 1))
          for c in (0, 1)] for a in (0, 1)]
    M = [[F(sum((-1)**(a*i+c*j)*D[a][c]
                for a, c in product((0, 1), repeat=2)), 2)
          for j in (0, 1)] for i in (0, 1)]
    atoms = [(F(a, b), M[i][j]**2*a**4*b**6)
             for i, a in enumerate([7, 3]) for j, b in enumerate([7, 3])]
    assert M[0][1]**2 != M[1][0]**2
    assert all(sum(w*z**s for z, w in atoms) == direct[s] for s in lag)
    assert sum(w/z for z, w in atoms) != direct[1]
    assert all(w > 0 for _, w in atoms)
    print(f"Transfer: {2**N} paths, {len(lag)} lags, signed ratios 3/7, 1, 7/3")
    return atoms


def polynomials(atoms):
    # In formal variable x, exp(x atanh(w)) solves
    # (1-w^2)f'=x f. Compare with expansion from literal powers.
    n = 20
    a = [[F(0)]*(n+1) for _ in range(n+1)]
    a[0][0] = F(1)
    for j in range(n):
        for k in range(j+2):
            a[j+1][k] = ((j-1)*a[j-1][k] + (a[j][k-1] if k else 0))/(j+1)
    powers = [F(1)] + [F(0)]*n
    for k in range(n+1):
        assert all(a[j][k] == powers[j]/factorial(k) for j in range(n+1))
        powers = [sum((powers[j-l]/l for l in range(1, j+1, 2)), F(0))
                  for j in range(n+1)]
    # A rational pair of Fourier weights at opposite w. Take 4ρ/π=1,
    # and real part of (2-3i) exp(i x atanh w).
    verified = 0
    for n, w0 in product([1, 2, 4, 7, 11, 20], [F(1, 7), F(-2, 5)]):
        q = [sum(a[j][k]*w0**j for j in range(n+1))*[2, 3, -2, -3][k % 4]
             for k in range(n+1)]
        h = F(1, 1009)
        c = [sum(q[j]*comb(j, k)*(-1)**k/h**j for j in range(k, n+1))
             for k in range(n+1)]
        def evaluate(p, x):
            return sum(v*x**j for j, v in enumerate(p))
        lhs = sum(m*evaluate(q, (1-z)/h)**2 for z, m in atoms)
        assert all(evaluate(q, (1-z)/h) == evaluate(c, z) for z, _ in atoms)
        moments = [sum(m*z**j for z, m in atoms) for j in range(2*n+1)]
        rhs = sum(c[k]*c[l]*moments[k+l] for k in range(n+1) for l in range(n+1))
        assert lhs == rhs and rhs > 0
        verified += 1
    print(f"Strip polynomials: 441 Taylor coefficients, {verified} exact squares")


def power_tests():
    # The leading compression is positive, yet the first temporal
    # difference after cancellation gives a negative form of order a^10.
    for n in range(2, 101):
        a = F(1, n)
        u, v = 1-a, 1-a/4
        z, y = u**n, v**n
        q = F(1, 2)
        positive, negative = (1-z)*(q-z), (1-y)*(q-y)
        assert positive+negative > 0 and negative < 0
        excess = -a**8*(v-u)**2*negative
        assert a**10/50 < excess < a**10/20
    count = 0
    for n in range(11):
        D = 2**n
        for k in range(1, 129):
            x = D*F(k, 128)
            j = 0
            while x >= 2**(j+1):
                j += 1
            assert j <= n
            y = x/2**j
            # e^{-y} > 1/9, 1-e^{-y} >= y/(1+y) on (0,2].
            minor = F(1, 9*2**(10*j))*y/(1+y)
            assert minor >= F(1, 27)*x*x/(1+x)**12
            count += 1
    print(f"Power tests: 99 exact degree-one cancellations, {count} dyadic bounds")


if __name__ == "__main__":
    group()
    spare()
    polynomials(transfer())
    power_tests()
