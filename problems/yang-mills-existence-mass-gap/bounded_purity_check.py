#!/usr/bin/env python3
"""Exact finite checks for bounded-purity.tex (Python standard library only)."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def partitions(n, m=None):
    if n == 0:
        yield ()
        return
    if m is None:
        m = n
    for k in range(min(m, n), 0, -1):
        for p in partitions(n-k, k):
            yield (k,) + p


def distinct(p, r):
    return factorial(r) * sum(prod(term) for term in combinations(p, r))


def cycle_counts(r):
    """Signs and cycle lengths, grouped to accelerate the exact tests."""
    counts = {}
    for perm in permutations(range(r)):
        lengths = []
        used = set()
        for a in range(r):
            if a in used:
                continue
            b, k = a, 0
            while b not in used:
                used.add(b)
                k += 1
                b = perm[b]
            lengths.append(k)
        key = tuple(sorted(lengths))
        counts[key] = counts.get(key, 0) + (-1)**(r-len(lengths))
    return counts


def test_powers():
    cases = small = 0
    for g in range(1, 5):
        r = g+1
        cycles = cycle_counts(r)
        samples = [v for n in range(1, 12) for v in partitions(n)]
        samples.extend((k,)*g+(1, 1) for k in (10, 1000, 10**8))
        for counts in samples:
            p = tuple(Q(c, sum(counts)) for c in counts)
            d = [None] + [sum(x**q for x in p) for q in range(1, r+1)]
            D = distinct(p, r)
            assert D == sum(a*prod(d[q] for q in z) for z, a in cycles.items())
            S = sum(p[g:])
            assert S**g <= D
            W = 1/p[0]
            assert W <= 1/d[2]
            if W <= g+Q(1, 2):
                assert d[2]/p[0]**2 <= g+Q(1, 4)
            if D*(2*g)**g <= 1:
                small += 1
                assert (S/p[0])**g <= (2*g)**g * D
                p2 = tuple(x*x/d[2] for x in p)
                assert distinct(p2, r) <= (4*g)**r * D**2
            cases += 1
    return cases, small


def frequencies(g):
    r = g+1
    p = [1]+[0]*r
    for q in range(1, r+1):
        p = [sum(comb(k+g-1, k)*p[i-q*k] for k in range(i//q+1))
             for i in range(r+1)]
    # Independent logarithmic-derivative recurrence.
    b = [1]
    for n in range(1, r+1):
        v = sum(g*sum(j for j in range(1, k+1) if k % j == 0)*b[n-k]
                for k in range(1, n+1))
        assert v % n == 0
        b.append(v//n)
    assert p == b
    return b[-1]


def ceiling_log2(k):
    return (k-1).bit_length()


def constants(g):
    r = g+1
    R = frequencies(g)
    H = 5*r*ceiling_log2(r)    # 1/h.
    assert H >= 10
    # Exact ceiling of log(4g)/log(1+9h/10).
    def large(k):
        return (10*H+9)**k >= 4*g*(10*H)**k
    k = 1
    while not large(k):
        k *= 2
    a, b = 0, k
    while a+1 < b:
        m = (a+b)//2
        if large(m):
            b = m
        else:
            a = m
    assert large(b) and not large(b-1)
    J = 3*b
    B = factorial(r)*r**r*(2*g)**g
    K = 2*(3**(6*R)+1)*B
    C = (4*g)**r*K**3
    P = H**2+4*(1+ceiling_log2(C*r**r))
    assert C >= (2*g)**g and K >= 1
    assert 2*P >= 10*H and 4*g*P >= R-1
    assert (P//4-1) >= ceiling_log2(C*r**r)
    assert all((4*g)**r*K**i <= C for i in range(4))
    print(f"g={g}  R={R}  J={J}  P={P}  c=1/(2^{J} P)")


def newton(nodes, vals):
    """Return the monomial coefficients of the interpolating polynomial."""
    table = vals[:]
    total = [Q(0)]*len(nodes)
    basis = [Q(1)]
    for k, node in enumerate(nodes):
        for i, a in enumerate(basis):
            total[i] += table[0]*a
        basis = [x-node*y for x, y in zip([0]+basis, basis+[0])]
        table = [(table[i+1]-table[i])/(nodes[i+k+1]-nodes[i])
                 for i in range(len(table)-1)]
    return total


def test_interpolation():
    cases = 0
    for g in (1, 2, 3):
        R = frequencies(g)
        for N in (max(2, (R-1+2*g-1)//(2*g)), R+3):
            d = 2*g*N//(R-1)
            s0 = 2*g*N
            assert d >= 1 and 2*(R-1)*d >= s0
            for m in sorted({2, min(6, R), min(10, R)}):
                z = [Q(i, m-1) for i in range(m)]
                # Endpoints, accidental repeated frequencies and close nodes.
                if m > 3:
                    z[2] = z[1]+Q(1, 10**5)
                bases = z+[z[1], z[-1]]
                b = [(-1)**i*(2*i+1) for i in range(len(bases))]
                def f(s):
                    return sum(a*x**s for x, a in zip(bases, b))
                samples = [f(s0+j*d) for j in range(m)]
                for s in sorted({4*g*N, 4*g*N+1, 7*g*N, 8*g*N}):
                    assert (R-1)*d <= s-s0 <= 6*(R-1)*d
                    nodes = [x**d for x in z]
                    coeffs = newton(nodes, [x**(s-s0) for x in z])
                    assert sum(abs(c) for c in coeffs) <= 3**(6*R)
                    assert f(s) == sum(c*a for c, a in zip(coeffs, samples))
                    cases += 1
    return cases


def model(t, s, u, v):
    """Return W and Z of a symmetric trace with changing multiplicities.

    Z = 1 + 2^(sum sides)*(19/20)^volume
          + 2^(sum pair products - volume).
    """
    a = s*u*v
    weights = ((1, Q(1)), (2**(s+u+v), 2*Q(19, 20)**a),
               (2**(s*u+s*v+u*v), Q(2)**(s+u+v-a)))
    top = max(x for _, x in weights)
    Z = sum(m*x**t for m, x in weights)
    return Z/top**t, Z, top


def test_spatial():
    n = crossed = 0
    for t, u, v in product(range(2, 5), range(2, 5), range(2, 5)):
        for s in range(t+1, 8):
            W, Z, lam = model(t, s, u, v)
            assert Z == model(s, t, u, v)[1]
            for S in range(s, 10):
                W2, Z2, lam2 = model(t, S, u, v)
                assert Z2**s <= Z**S
                assert lam**S <= model(s, S, u, v)[1] <= lam2**(s-t)*Z2
                assert W2**(s-t) <= W**S
                crossed += lam > 1 and lam2 == 1
                n += 1
    assert crossed > 0
    return n, crossed


def test_signed_polynomial():
    # At (t,s,2,2) the last block below has multiplicity 2^(s+4).
    # In the transverse direction its multiplicity is 2^(qt+4).
    g, N = 2, 3
    t, r = 2*N, g+1
    R = frequencies(g)
    assert 2*g*N >= R-1
    d = 2*g*N//(R-1)
    sides = sorted({2*g*N+i*d for i in range(R)} | {4*g*N, 5*g*N, 8*g*N})
    cases = 0
    for s in sides:
        full = [0]
        trunc = [0]
        for q in range(1, r+1):
            z = 2*Q(1, 2)**(q*t*4)
            assert 0 < z < 1
            full.append(1+2**(q*t+4)*z**s)
            trunc.append(1+z**s)
            assert full[-1] == 1+2**(s+4)*(2*Q(1, 2)**(4*s))**(q*t)
        def D(F):
            return F[1]**3-3*F[1]*F[2]+2*F[3]
        def repeated(m):
            x = Q(1, 2)**(4*s*t)
            return 6*(comb(m, 2)*x**2+comb(m, 3)*x**3)
        assert D(full) == (
            6*(comb(2**(s+4), 2)*(2*Q(1, 2)**(4*s))**(2*t)
               +comb(2**(s+4), 3)*(2*Q(1, 2)**(4*s))**(3*t)))
        assert D(trunc) == repeated(2**s) > 0
        assert D(full) > D(trunc)
        assert abs(D(full)-D(trunc)) <= 6*3*3**2*max(
            a-b for a, b in zip(full, trunc))
        cases += 1
    return cases


def test_short_time():
    # The lower time bound in the rectangular criterion includes n.
    g, n, r, side = 2, 3, 3, 6
    R = frequencies(g)
    C = (4*g)**r*(2*(3**(6*R)+1)*6*r**r*(2*g)**g)**3
    assert 2*g*n >= R-1 and R == 10 and C < 2**332
    excited = Q(2**432, 2**(n*side**3))
    assert excited == Q(1, 2**216) and 3*excited**2 < Q(1, 2*C)
    k = 2
    short_tail = Q(2**432-1, 2**(k*side**3))
    assert k < n and 2*g*k >= side and 2*short_tail**3 > 1
    return "ok"


if __name__ == "__main__":
    print("short-time countertest", test_short_time())
    print("spectra and small-D cases", test_powers())
    print("extrapolations", test_interpolation())
    print("spatial extensions and top-block changes", test_spatial())
    print("signed polynomial and multiplicity checks", test_signed_polynomial())
    for g, R in [(1, 2), (2, 10), (3, 51), (4, 252), (8, 164560)]:
        assert frequencies(g) == R
        constants(g)
    print("All finite algebraic checks passed.")

