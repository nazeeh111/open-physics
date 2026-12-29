"""Recover CUTP_8 facet normals from tight cuts. All operations are exact."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path

EDGES = list(combinations(range(8), 2))
CUTS = [tuple((x >> i ^ x >> j) & 1 for i, j in EDGES) for x in range(128)]
SPECIAL = {
    66: (2, 2, 2, 1, 1, 1, 1, 1),
    75: (2, 2, 1, 1, 1, 1, 1),
    115: (2, 1, 1, 1, 1, 1, 1, 1),
    125: (2, 1, 1, 1, 1, 1),
    145: (1,) * 7,
    146: (1,) * 5,
    147: (1,) * 3,
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def primitive(v):
    d = gcd(*v)
    return tuple(x // d for x in v) if d else ()


def normal(mask):
    """A rank-27 homogeneous system, followed by an integer null vector."""
    require(1 <= mask < 2**128 and mask & 1, "tight-cut mask")
    pivots = {}
    for i, row in enumerate(CUTS):
        if not (mask >> i & 1):
            continue
        w = row
        for j in sorted(pivots):
            if w[j]:
                v = pivots[j]
                w = tuple(v[j] * x - w[j] * y for x, y in zip(w, v))
        if any(w):
            pivots[next(j for j, a in enumerate(w) if a)] = primitive(w)
    require(len(pivots) == 27, "incorrect facet dimension")
    free, = set(range(28)) - pivots.keys()
    c = [int(j == free) for j in range(28)]
    for j in sorted(pivots, reverse=True):
        v = pivots[j]
        s = sum(x * y for x, y in zip(c, v))
        c = [x * v[j] for x in c]
        c[j] = -s
        c = primitive(c)
    if sum(c) > 0:
        c = tuple(-v for v in c)
    values = [sum(a * b for a, b in zip(c, cut)) for cut in CUTS]
    require(max(values) == 0 and sum(c) < 0, "not supporting")
    require(sum(1 << i for i, v in enumerate(values) if v == 0) == mask, "tight list")
    return c


def factored(c, shape):
    """Recover the signs, including the sign on the possible reference vertex."""
    vertices = sorted({x for e, a in zip(EDGES, c) if a for x in e})
    m = {e: v for e, v in zip(EDGES, c)}
    for start in sorted(set(shape)):
        b = [0] * 8
        i = vertices[0]
        b[i] = start
        for j in vertices[1:]:
            b[j] = m[i, j] // start
        if tuple(sorted((abs(t) for t in b if t), reverse=True)) != shape:
            continue
        if all(b[i] * b[j] == m[i, j] for i, j in EDGES):
            require(sum(t*t for t in b) - 1 == -2 * sum(c), "wrong constant")
            return tuple(b)
    raise ValueError("square factorization")


def verify(folder):
    masks = (folder / "roots.txt").read_text(encoding="ascii").splitlines()
    require(len(masks) == 147, "orbit count")
    seen = set()
    ratios = []
    factors = {}
    for num, text in enumerate(masks, 1):
        require(len(text) == 32, "mask width")
        mask = int(text, 16)
        c = normal(mask)
        s = -sum(c)
        n = sum(v*v for v in c)
        degrees = [sum(t*t for e, t in zip(EDGES, c) if i in e) for i in range(8)]
        invariant = (s, n, mask.bit_count(), tuple(sorted(degrees)))
        require(invariant not in seen, "duplicated orbit signature")
        seen.add(invariant)
        if num in SPECIAL:
            factors[num] = factored(c, SPECIAL[num])
        else:
            ratios.append(Fraction(n, s*s))
    require(len(ratios) == 140 and max(ratios) == Fraction(41, 24), "energy screen")
    require(max(ratios) * Fraction(5, 9) < Fraction(49, 50)**2, "energy margin")
    print("CUTP8", len(seen), "distinct facet orbits,", len(ratios), "energy bounds")
    for num, b in factors.items():
        print("square", num, *b)
    return factors


if __name__ == "__main__":
    verify(Path(__file__).resolve().parents[1] / "data")
