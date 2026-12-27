"""Check the eight-dimensional local strategy in readouts.tex exactly.

Coordinates of the joint input are (referee address, Alice basis, Bob
basis). The program constructs the local permutations and contracts
both Bell states, without building a floating point eigenvector.
"""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from readouts import S, ONE, ZERO, t, h, require

ADDRESSES = range(4)
LABELS = (0, 3)
BASIS = list(product(ADDRESSES, LABELS))
ROWS = list(product(ADDRESSES, BASIS, BASIS))


def local_flip(wire):
    """Test wire is 2 for the first bit and 1 for the second."""
    other = wire ^ 3
    flip = {}
    for z in LABELS:
        for u, v in [
            ((z, z), (z ^ wire, z)),
            ((z ^ other, z), (z ^ other ^ 3, z ^ 3)),
            ((z ^ 3, z), (z, z ^ 3)),
        ]:
            require(flip.setdefault(u, v) == v, "permutation")
            require(flip.setdefault(v, u) == u, "inverse")
    require(set(flip) == set(BASIS), "domain")
    return flip


def mixed_bit(state, wire):
    x, z = state
    return (z if x == z else z ^ 3) & wire


def response(wire):
    """Return the physical output address and the private bit."""
    flip = local_flip(wire)
    out = {}
    other = wire ^ 3
    zero = [v for v in BASIS if mixed_bit(v, wire) == 0]
    for u, (bit, label) in zip(zero, product((0, other), LABELS), strict=True):
        require(mixed_bit(flip[u], wire) == wire, "test bit")
        out[u] = (bit, label)
        out[flip[u]] = (bit ^ wire, label)
    require(set(out.values()) == set(out) == set(BASIS), "local response")
    return out


def groups(question):
    """Each quartet is one Bell insertion with fixed unused systems."""
    whole = {x: x for x in BASIS}
    a, b = whole, whole
    if question in (1, 2):
        a, b = response(3 ^ question), response(question)
    families = {}
    for r, i, j in ROWS:
        x, z = a[i]
        y, u = b[j]
        if r == ((x & (3 ^ question)) | (y & question)):
            rest = (x & question, z, y & (3 ^ question), u)
            families.setdefault(rest, []).append((r, i, j))
    require(len(families) == 16, "residual dimension")
    for group in families.values():
        require(sorted(r for r, _, _ in group) == list(ADDRESSES), "four rows")
    return families.values()


def projected(v, families):
    """Project onto normalized equal sums of disjoint quartets."""
    y = dict.fromkeys(ROWS, ZERO)
    for group in families:
        value = sum(v[k] for k in group) / 4
        for k in group:
            y[k] = value
    return y


def vectors():
    v = [dict.fromkeys(ROWS, ZERO) for _ in range(4)]
    for r, z in product(ADDRESSES, LABELS):
        v[0][r, (r, z), (z, z)] += ONE
        v[3][r, (z, z), (r, z)] += ONE
        for f in [1, 2]:
            a, b = 3 ^ f, f
            x, y = z ^ ((r ^ z) & a), z ^ ((r ^ z) & b)
            v[f][r, (x, z), (y, z)] += h
            if r == z ^ 3:
                v[f][r, (z ^ b, z), (z ^ a, z)] += h * t
            if r == z ^ b:
                v[f][r, (z ^ a, z ^ 3), (z ^ a, z)] += h * t
    return v


def squared(v):
    return sum(x * x for x in v.values())


def game():
    v = vectors()
    state = {k: sum(x[k] for x in v) for k in ROWS}
    norm = squared(state)
    require(norm.sign() > 0, "input")
    require(norm == (4 + S) * (4 + 2 * h * h * (2 + t * t)), "mass identity")
    successes = []
    for f in ADDRESSES:
        families = groups(f)
        require(projected(v[f], families) == v[f], "row membership")
        accepted = projected(state, families)
        require(all(4 * accepted[k] == (4 + S) * v[f][k] for k in ROWS), "eigenvector")
        successes.append(squared(accepted) / norm)
    require(sum(successes) / 4 == (4 + S) / 16, "mean")
    require(successes[0] == successes[3] and successes[1] == successes[2], "symmetry")
    print("All 256 coordinates and four questions checked exactly.")
    print("The normalized input wins with probability (4+s)/16.")


if __name__ == "__main__":
    game()
