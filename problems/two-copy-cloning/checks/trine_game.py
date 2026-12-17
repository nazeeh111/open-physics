#!/usr/bin/env python3
"""Exact polynomial checks for the three-cycle blocks.

Each of the four accepted vectors is multiplied by 4t. Their entries are
integer polynomials of degree at most two. The Gram identities have degree
at most four, as do the four eigenvector equations after clearing s and e.
Five distinct substitution points suffice. No floating point is used.
"""
from itertools import product

BITS = range(2)
SLOTS = range(8)
ROWS = list(product(BITS, repeat=2))
POSITIONS = list(product(range(4), SLOTS, SLOTS))
LEFT = (0, 3, 5, 1, 4, 7, 2, 6)


def check(value, reason):
    if not value:
        raise ValueError(reason)


def swap(x):
    return x % 2 + (x // 2 % 2) * 4 + (x // 4) * 2


def index(r, a, b):
    return 64 * r + 8 * a + b


def times_projector(y, gates):
    """Each triple is (player, referee position, inverse permutation)."""
    z = list(y)
    for player, site, perm in gates:
        out = [0] * len(z)
        step = 2 if site == 0 else 1
        for u, f, g in product(range(4), range(4), SLOTS):
            if u & step:
                continue
            k, l = perm[f], perm[f + 4]
            i = index(u, k, g) if not player else index(u, g, k)
            j = index(u + step, l, g) if not player else index(u + step, g, l)
            out[i] = out[j] = z[i] + z[j]
        z = out
    return z


def test_point(t, left=LEFT, rotate=False):
    std = tuple(SLOTS)
    second = tuple(map(swap, std))
    right = tuple(map(swap, left))
    check(all(sorted(p) == list(SLOTS) for p in [left, right]), "bad permutation")
    gates = (((0, 0, std), (0, 1, second)),
             ((0, 0, left), (1, 1, right)),
             ((0, 1, right), (1, 0, left)),
             ((1, 0, std), (1, 1, second)))
    f = 4 * t
    a = 2 - t - t*t  # 4td
    h = [[0]*256 for _ in range(4)]
    for r, (i, j) in enumerate(ROWS):
        for e in BITS:
            h[0][index(r, 2*r+e, 7*e)] += a
            h[3][index(r, 7*e, 2*r+e)] += a
        for k, w in enumerate([f, f, f*t, 0]):
            h[1][index(r, left[4*i+k], right[4*j+k])] += w
            h[2][index(r, right[4*j+k], left[4*i+k])] += w
    if rotate:
        h[2] = [h[2][index(r ^ 1, u, v)] for r, u, v in POSITIONS]
    y = list(map(sum, zip(*h)))
    for j, g in enumerate(gates):
        check(times_projector(h[j], g) == [4*u for u in h[j]], "accepted vector")
        if 1 <= j <= 2:
            check(times_projector(h[0], [g[1]]) == times_projector(h[3], [g[0]]),
                  "endpoint agreement")
            den, num = t, 4*t+2
        else:
            den, num = a, 5*a+16*t
        check([den*x for x in times_projector(y, g)] == [num*v for v in h[j]],
              "projected sum")
    k = (4+2*t*t)*f*f + 4*a*a + 8*a*f
    j = k + (2+4*t)*f*f + 2*a*a
    diag = [j, k, k, j]
    for r, z in product(range(4), repeat=2):
        gram = sum(y[64*r+p]*y[64*z+p] for p in range(64))
        check(gram == (diag[r] if r == z else 0), "referee Gram matrix")


def main():
    for t in range(2, 7):
        test_point(t)
    print("Five interpolation points passed for the degree-four identities")
    for kwargs in ({"rotate": True}, {"left": tuple(SLOTS)}):
        try:
            test_point(2, **kwargs)
        except ValueError as exc:
            print("Rejected altered input at", exc)
        else:
            raise ValueError("failed negative control")


if __name__ == "__main__":
    main()
