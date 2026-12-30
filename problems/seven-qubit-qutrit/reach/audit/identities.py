"""Finite checks of signs, weight multipliers and the middle inclusion matrix.

Only the five-qubit trilinear and spin-channel tests are exhaustive identities
at the indicated sizes. The subset calculations exercise the general proof at
specified orders. They are not its proof for arbitrary n.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def test(ok, why):
    if not ok:
        raise ArithmeticError(why)


def labels(n, weights):
    for k in weights:
        for sites in combinations(range(n), k):
            for letters in product("XYZ", repeat=k):
                yield tuple(zip(sites, letters))


def act(op, j):
    # The phase is the exponent of i, kept as an integer modulo four.
    y, phase = j, 0
    for site, p in op:
        m = 1 << site
        if p in "YZ" and j & m:
            phase += 2
        if p in "XY":
            y ^= m
        if p == "Y":
            phase += 1
    return y, phase % 4


def trilinear():
    # Record, for every pair of basis inputs (h,w), the action on z of
    # Q(h,w) = sum_E 2^(2-wt(E)) [h,Ew] E for wt(E) <= 2.
    # A term is real because the same Pauli occurs twice.
    all5 = range(32)
    A = [[[{} for _ in all5] for _ in all5] for _ in all5]
    for op in labels(5, (0, 1, 2)):
        action = [act(op, j) for j in all5]
        for w, (u, p) in enumerate(action):
            # epsilon = [[0,1],[-1,0]]
            h = 31-u
            for z, (out, q) in enumerate(action):
                test((p+q) % 2 == 0, "phase")
                s = (-1)**(h.bit_count() + (p+q)//2)
                table = A[h][w][z]
                table[out] = table.get(out, 0) + s*(4 >> len(op))
    count = 0
    for h, z, w in product(all5, repeat=3):
        lhs, rhs = A[h][w][z], A[h][z][w]
        for i in {h} | lhs.keys() | rhs.keys():
            expect = 4*(-1)**z.bit_count() if i == h and z+w == 31 else 0
            test(lhs.get(i, 0)-rhs.get(i, 0) == expect, ("pairing", h, z, w, i))
        count += 1
    test(count == 32768, "trilinear basis")
    print("Five-site trilinear identity on all", count, "ordered triples.", flush=True)


def channels():
    # All input strings, sign by parity of mismatched nonidentity letters.
    for n, weights in ((5, (0, 1)), (7, (0, 2))):
        probes = [(op, (3 if not op else 1) if n == 7 else 2) for op in labels(n, weights)]
        count = 0
        for w in product("IXYZ", repeat=n):
            grade = n - w.count("I")
            if grade % 2:
                val = 0
            else:
                val = 2*sum(s*(-1)**sum(w[j] != "I" and w[j] != p for j, p in op)
                            for op, s in probes)
            target = (1 << n)*({5: 2, 7: 3}[n] if grade == 0 else int(grade == 2))
            test(val == target, ("channel", n, w))
            count += 1
        print(n, "sites, channel multipliers verified on", count, "Pauli strings.", flush=True)


def middle(t):
    n = 2*t+1
    factors = [(-1)**i * factorial(i)*factorial(t-i) for i in range(t+1)]
    den = factorial(t+1)
    upper = [sum(1 << j for j in S) for S in combinations(range(n), t+1)]
    masks = {r: [r ^ (1 << i) for i in range(n) if (r >> i) & 1] for r in upper}
    for j in upper:
        for i in upper:
            v = sum(factors[(k & ~j).bit_count()] for k in masks[i])
            test(v == den*int(i == j), ("middle", t, i, j))
    print("Middle inclusion order", t, "checked", len(upper)**2, "inverse entries.", flush=True)


def rank(rows):
    pivots = {}
    for r in rows:
        v = list(map(Q, r))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [a/v[i] for a in v]
                break
            v = [a-v[i]*b for a, b in zip(v, pivots[i])]
    return len(pivots)


def layers():
    count = 0
    for n in range(3, 10):
        masks = [[sum(1 << i for i in s) for s in combinations(range(n), j)]
                 for j in range(n+1)]
        for t in range(1, n-1):
            M = [[int((i & j) == i) for i in masks[t]] for j in masks[t+1]]
            r = rank(M)
            test(r == min(comb(n, t), comb(n, t+1)), "layer rank")
            count += 1
    print("Rational ranks of all", count, "inclusion maps in the stated range for 3 to 9 sites.")
    for t in range(1, 6):
        middle(t)


def fields():
    # Verify the budget identity as polynomials of degree two by interpolation.
    for t in map(Q, [-1, 0, 1]):
        left = t*t + (1+t)**2/2 + Q(2, 5)
        right = (3*t+1)**2/6 + Q(11, 15)
        test(left == right, "field budget")
    test(Q(11, 15) - Q(1411, 2000) == Q(167, 6000), "strict gap")
    print("Field comparison verified. Gap", Q(167, 6000))


if __name__ == "__main__":
    fields()
    layers()
    trilinear()
    channels()
