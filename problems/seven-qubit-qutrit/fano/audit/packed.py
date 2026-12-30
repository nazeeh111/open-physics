"""Separate binary rank computation on the four supplied incidence masks.

Use the transpose of the homogeneous lift and matrix entries on subsets.
The row order, the local diagonal basis and the direction of elimination
are independent of the implementation in checks/family.py.
"""
from itertools import combinations, product
from math import comb

# Decimal row labels are derived from the four hex bitmasks in the paper.
HEX = ["38050010080021801100040804182301", "01007400300008100228010005c11059",
       "1a2008a02842906a0000400883404c5a", "00810500000912500205084001300008"]


def exponents(t, k):
    if k == 1:
        yield (t,)
    else:
        for x in range(t+1):
            for tail in exponents(t-x, k-1):
                yield (x,)+tail


def patterns(n, d):
    # Each active site is one of |0><0|, |1><0| and |0><1|.
    for w in range(d):
        for sites in combinations(range(n), w):
            for chars in product(((0, 0), (1, 0), (0, 1)), repeat=w):
                output = sum(a << i for i, (a, b) in zip(sites, chars))
                source = sum(b << i for i, (a, b) in zip(sites, chars))
                mask = sum(1 << i for i in sites)
                yield mask, output, source


def transpose(masks, n, d, e):
    k = len(masks)
    ops = list(patterns(n, d))
    rows = []
    for m in masks:
        values = []
        for j in range(1 << n):
            z = 0
            for bit, (h, u, v) in enumerate(ops):
                if j & h == u and m & (1 << (j ^ u ^ v)):
                    z |= 1 << bit
            values.append(z)
        rows.append(values)
    off = {v: i*len(ops) for i, v in enumerate(exponents(e-1, k))}
    for alpha in exponents(e, k):
        dirs = [(i, off[alpha[:i]+(x-1,)+alpha[i+1:]]) for i, x in enumerate(alpha) if x]
        for j in range(1 << n):
            yield sum(rows[i][j] << shift for i, shift in dirs)


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            j = (x & -x).bit_length()
            if j in pivots:
                x ^= pivots[j]
            else:
                pivots[j] = x
                break
    return len(pivots)


def main():
    masks = list(map(lambda x: int(x, 16), HEX))
    n, k, d, e = 7, 4, 3, 5
    m = (1 << n)*comb(k+e-1, e)
    c = len(list(patterns(n, d)))*comb(k+e-2, e-1)
    r = rank(transpose(masks, n, d, e))
    if (r, m, c) != (7168, 7168, 7385):
        raise ValueError("different rank or dimensions")
    print("Transpose, separate basis. Rows", m, "columns", c, "binary rank", r, flush=True)
    # Repeating a generator gives a real base point, so full row rank
    # would be a false positive even at small sizes.
    if rank(transpose([9, 9], 2, 2, 2)) == 12:
        raise ValueError("dependent control incorrectly covered")


if __name__ == "__main__":
    main()
