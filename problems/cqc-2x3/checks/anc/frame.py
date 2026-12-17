"""Independent Gram check for the 8/3 discrimination bound of Evidence Press.

Integer arithmetic only. The matrix is for the dual fourth-degree inequality
times the squared norm of the normal to the plane (degree six altogether).
"""
from collections import Counter
from itertools import combinations_with_replacement as pairs, product
import json
from math import gcd
from pathlib import Path


def require(condition, text):
    if not condition:
        raise ValueError(text)


def certify_psd(a):
    rank = 0
    while a:
        p, *row = a[0]
        require(p > 0 or (p == 0 and not any(row)), "nonpositive pivot with a nonzero row")
        tail = [r[1:] for r in a[1:]]
        if p:
            rank += 1
            tail = [[p * b - c * d for b, d in zip(r, row)]
                    for r, c in zip(tail, row)]
            divisor = max(1, gcd(*(x for r in tail for x in r)))
            tail = [[x // divisor for x in r] for r in tail]
        a = tail
    return rank


# Sparse entries of diag(1,0,-1), diag(0,1,-1), cyclic shift, inverse.
I = {(j, j): 1 for j in range(3)}
S = {((j + 1) % 3, j): 1 for j in range(3)}
D = [{(j, j): 1, (2, 2): -1} for j in range(2)]


def transpose(a):
    return {(j, i): v for (i, j), v in a.items()}


def multiply(a, b):
    c = Counter()
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            if j == k:
                c[i, l] += x * y
    return c


W = [*D, S, transpose(S)]


def target():
    # Keys are the test pair, sorted indices for conjugates, then for entries.
    coeff = Counter()
    for a, b in product(range(4), repeat=2):
        x, y = transpose(W[a]), W[b]
        same = (a < 2) == (b < 2)
        xy = multiply(x, y)

        def add(scale, first, second=I):
            for ((i, j), c), ((k, l), d), m in product(
                    first.items(), second.items(), range(3)):
                coeff[a, b, *sorted((i, k, m)), *sorted((j, l, m))] += scale * c * d

        add(2 * sum(xy[j, j] for j in range(3)), I)
        add(2 if same else 6, xy)
        add(2 if same else 6, multiply(y, x))
        add(-7 if same else -3, x, y)
    return coeff


def rows(w):
    # Represent z_0(S^{-w} v, S^{-w} A S^w, B) by lists of signed terms.
    for i, j in pairs(range(3), 2):
        for k, a in product(range(3), range(4)):
            if (i + j - k + (0, 0, 1, 2)[a]) % 3:
                continue
            if a < 2:
                s = (a + w) % 3
                factors = [(s, 1)] if s < 2 else [(0, -1), (1, -1)]
            else:
                factors = [(a, 1)]
            yield [((i + w) % 3, (j + w) % 3, (k + w) % 3, b, d)
                   for b, d in factors]


def check():
    data = json.loads(Path(__file__).with_name("frame.json").read_text())
    require(len(data) == 301 and all(type(x) is int for x in data), "bad data")
    h = [[0] * 24 for _ in range(24)]
    scale = data[0]
    require(scale > 0, "nonpositive denominator")
    for (i, j), c in zip(pairs(range(24), 2), data[1:]):
        h[i][j] = h[j][i] = c
    rank = certify_psd(h)
    require(rank == 19, "unexpected rank")
    diff = Counter({k: c * scale for k, c in target().items()})
    for w in range(3):
        basis = list(rows(w))
        require(len(basis) == 24, "row count")
        for p, q in product(range(24), repeat=2):
            for (i, j, k, a, s), (u, v, l, b, t) in product(basis[p], basis[q]):
                diff[a, b, *sorted((i, j, l)), *sorted((k, u, v))] -= h[p][q] * s * t
    require(not any(diff.values()), "Gram polynomial mismatch")
    print("Frame bound verified. Gram order 24, rank", rank,
          "and 16 x 10 x 10 complex coefficients checked, including implicit zeros.")


if __name__ == "__main__":
    check()
