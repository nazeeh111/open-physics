#!/usr/bin/env python3
"""Check a fixed eight-qubit input directly in the computational basis.

All amplitudes here are real polynomials in the unique s in (5,6)
satisfying s^3 = 2s^2 + 17s - 2. We keep the common normalization
factor outside the vectors. A pair of Bell tests divides the squared
contraction by four, and averaging the four questions divides by four
again. This file needs only Python 3.10+.
"""

from collections import defaultdict
from itertools import product

if not __debug__:
    raise SystemExit("Use ordinary Python without -O.")

ZERO = (0, 0, 0)
G = (7, 1, 2, 4, 0, 5, 6, 3)
BASIS = list(product(range(4), range(8), range(8)))


def add(p, q):
    return tuple(i + j for i, j in zip(p, q, strict=True))


def mul(p, q):
    a = [0] * 5
    for i, j in product(range(3), repeat=2):
        a[i + j] += p[i] * q[j]
    for h in (4, 3):
        a[h - 1] += 2 * a[h]
        a[h - 2] += 17 * a[h]
        a[h - 3] -= 2 * a[h]
    return tuple(a[:3])


def scale(k, p):
    return tuple(k * a for a in p)


def mass(vectors):
    total = ZERO
    for a in vectors:
        total = add(total, mul(a, a))
    return total


def swap(i):
    return ((i & 2) << 1) | ((i & 4) >> 1) | (i & 1)


def forward(table):
    return tuple(table.index(i) for i in range(8))


def addresses(x, g, same):
    h = tuple(swap(g[swap(i)]) for i in range(8))
    gates = [tuple(range(8)), forward(g), forward(h), tuple(range(8))]
    # Bob receives x and uses the gate normally indexed by 3-x.
    A, B = gates[x], gates[x if same else 3 - x]
    for r, a, b in BASIS:
        p, q = A[a], B[b]
        out = 0
        residual = 0
        for mask in (2, 1):
            mine, other = (q, p) if x & mask else (p, q)
            out |= (mine >> 1) & mask
            residual |= (other >> 1) & mask
        if r == out:
            yield (r, a, b), (residual, p & 1, q & 1)


def make_state():
    psi = defaultdict(lambda: ZERO)
    for x in range(4):
        for i, (u, a, b) in addresses(x, G, False):
            if u == 3 and a == b == 1 and x in (1, 2):
                value = (-2, 2, 0)
            elif (u, a, b) in ((0, 1, 1), (3, 0, 0)):
                value = (0, 4, 0) if x in (0, 3) else (0, -1, 1)
            else:
                value = ZERO
            psi[i] = add(psi[i], value)
    return [psi[i] for i in BASIS]


def read(psi, g=G, same=False):
    state = dict(zip(BASIS, psi, strict=True))
    squares = ZERO
    events = []
    ordered = []
    for x in range(4):
        groups = defaultdict(set)
        for i, y in addresses(x, g, same):
            groups[y].add(i)
        assert len(groups) == 16 and all(len(v) == 4 for v in groups.values())
        ordered.append(groups)
        events.append({frozenset(v) for v in groups.values()})
        totals = []
        for group in groups.values():
            value = ZERO
            for i in group:
                value = add(value, state[i])
            totals.append(value)
        squares = add(squares, mass(totals))
    return squares, events, ordered


def main():
    psi = make_state()
    assert len(psi) == 256 and sum(v != ZERO for v in psi) == 22
    m = mass(psi)
    assert m == (-256, 2360, 840)
    good, events, rows = read(psi)
    assert good == (-2704, 23464, 7400) == mul((4, 1, 0), m)
    reverse, reverse_events, reverse_rows = read(psi, forward(G))
    assert reverse_rows != rows and reverse_events == events and reverse == good
    assert tuple(G[G[i]] for i in range(8)) == (3, 1, 2, 0, 7, 5, 6, 4)
    wrong, other, _ = read(psi, same=True)
    assert other != events
    print("Fixed-state numerator, squared norm", good, m)
    print("Reversal relabels residual outputs and preserves every projector.")
    print("Identical response families on both players give numerator", wrong)
    # Bound the second numerator by 16 times half the squared norm.
    diff = add(scale(8, m), scale(-1, wrong))
    assert diff[0] + sum(min(c * 5**j, c * 6**j) for j, c in enumerate(diff[1:], 1)) > 0
    print("Score (s+4)/16 verified. The changed strategy scores below 1/2.")


if __name__ == "__main__":
    main()
