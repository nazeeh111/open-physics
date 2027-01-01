"""Exact volume and flux checks for cubic-grid line defects. Standard library only."""

import argparse
import json
from collections import Counter
from itertools import combinations, pairwise, product
from pathlib import Path

from cubes import (
    AXES,
    CORNERS,
    SCALE,
    ZERO,
    F,
    area,
    cases,
    cones,
    dot,
    geometry,
    mul,
    norm2,
    orbit,
    repaired,
    sub,
    weight,
)

DEN = 10**7 + 2
STANDARD = "000 012 120 201 222"
BASE = F(5290519, 10**6)
DEFECT = F(5317322, 10**6)
COST = F(1335, 100)
DEFECT_COST = F(3745, 100)


def name(m):
    return " ".join("".join(map(str, x)) for x in m)


def flux(X, P, certificate):
    """Integrate the boundary data and debit every potential internal jump."""
    level, field = certificate
    assert type(level) is int and level in (0, 1)
    owners, exterior, interior = cones(X, P, level)
    assert len(field) == len(owners)
    for block in field:
        assert len(block) == len(X)
        assert all(len(v) == 3 and all(type(x) is int for x in v) for v in block)
        assert all(
            norm2(sub(v, w)) <= DEN**2 for v, w in combinations([ZERO] + block, 2)
        )

    # The vector at a label outside this cube's list is zero throughout.
    border = sum(dot(field[t][owners[t]], a) for t, a in exterior)
    jump = 0
    for t, u, a in interior:
        jump += min([0] + [dot(sub(v, w), a) for v, w in zip(field[t], field[u])])
    seam = sum(
        dot(area(f), mul(k[1], AXES[k[0]]))
        for row in P
        for k, f in row.items()
        if isinstance(k, tuple)
    )
    assert 0 <= seam <= 6 and jump <= 0
    return seam + 2 * (border + jump) / DEN, len(owners)


def crossed(words):
    """Three independently chosen binary words of length two, one per axis."""
    m = set()
    for vertex in CORNERS:
        x, y, z = (word[k] for word, k in zip(words, vertex))
        axes = [y == 1 and z == 0, z == 1 and x == 0, x == 1 and y == 0]
        assert sum(axes) <= 1
        m.add(tuple(1 if chosen else 2 * k for chosen, k in zip(axes, vertex)))
    return min(orbit(m))


def frequencies():
    """Limiting fractions for the three-axis Thue-Morse example."""
    counts = Counter()
    pairs = list(product((0, 1), repeat=2))
    for words in product(pairs, repeat=3):
        m = crossed(words)
        assert (name(m) == STANDARD) == all(a != b for a, b in words)
        counts[m] += 2 ** sum(a != b for a, b in words)
    assert sum(counts.values()) == 6**3
    assert sum(c for m, c in counts.items() if name(m) == STANDARD) == 64
    return counts


def shell_check(m, X, shell):
    # Mismatch between an inward face and the boundary footprint, integrated
    # over h and divided by h^2. See the boundary-layer argument in README.
    if name(m) == STANDARD:
        w = weight(ZERO)
        t = (F(5, 4) + w) / 2
        raw = 9 * t * (F(1, 4) - w) / 2
        assert shell < F(1, 10**8)
        assert 2 * BASE + 4 * (raw + shell) <= COST
    else:
        corners = [x for x in X if weight(x)]
        mids = [x for x in X if not weight(x)]
        assert len(corners) * len(mids) <= 8
        for x in corners:
            for y in mids:
                # On a face through x there is a transverse slope >= 1.
                n = mul(2, sub(x, y))
                assert all(
                    max(abs(n[j]) for j in range(3) if j != k) >= 1 for k in range(3)
                )
        assert shell < F(7, 10)
        assert 2 * DEFECT + 4 * (6 + shell) <= DEFECT_COST


def line_deletions(intervals):
    """Evaluate all subsets of removed midpoints in one A15 cube."""
    points = [tuple(map(int, p)) for p in STANDARD.split()]
    a = [p for p in points if 1 not in p]
    b = [p for p in points if 1 in p]
    coefficients = []
    for k in range(4):
        values = set()
        for removed in combinations(b, k):
            sites = a + [v for v in b if v not in removed]
            for p in removed:
                e = AXES[p.index(1)]
                sites.extend((sub(p, e), sub(p, mul(-1, e))))
            values.add(intervals[min(orbit(sites))])
        assert len(values) == 1
        coefficients.append(values.pop())
    for j in range(4):
        low, high = coefficients[0]
        assert low > 0
        print("deletion coefficient", j, "in trillionths", low, high)
        coefficients = [(c - b, d - a) for (a, b), (c, d) in pairwise(coefficients)]


def verify(records):
    counts = cases()
    assert sum(counts.values()) == 108 and len(counts) == 10
    assert set(records) == set(map(name, counts))
    freq = frequencies()
    assert set(freq) <= set(counts)

    lo = hi = bound = 0
    intervals = {}
    print("A matching is listed by its doubled site coordinates.")
    print(
        "orbit  cones  full area in trillionths     lower bound     frequency /216   matching"
    )
    for m, mult in counts.items():
        X, V, P, flat = geometry(m)
        a, b, peak, shell = repaired(X, V, P)
        shell_check(m, X, shell)
        intervals[m] = (a, b)
        assert peak < F(47, 1000) and a <= b and flat <= b
        lower, n = flux(X, P, records[name(m)])
        assert isinstance(lower, F)
        assert lower * SCALE <= flat + sum(map(len, P))
        if name(m) == STANDARD:
            assert (a, b) == (5296950417246, 5296950417306)
            assert lower > BASE
        else:
            assert a >= 5396927622524
            assert lower > DEFECT
        print(
            f"{mult:3d} {n:7d}  [{a}, {b}] {lower * SCALE // 1} {freq[m]:8d}   {name(m)}"
        )
        lo += freq[m] * a
        hi += freq[m] * b
        bound += freq[m] * lower
    assert (lo // 216, -(-hi // 216)) == (5508791052310, 5508791052362)
    assert bound * SCALE // 216 >= 5428289000000
    assert (BASE - COST * F(1, 12500) - F(528833, 10**5)) / 50000 == F(2242, 10**11)
    assert F(24875, 10**6) / 50000 == F(4975, 10**10)
    line_deletions(intervals)
    h = F(1, 12500)
    assert BASE - COST * h == F(5289451, 10**6)
    assert DEFECT - BASE - (DEFECT_COST - COST) * h == F(24875, 10**6)
    assert BASE - COST * h - 4 * F(2, 10**8) / h == F(5288451, 10**6)
    print("Thue-Morse construction in trillionths", lo // 216, -(-hi // 216))
    print("Thue-Morse boundary lower bound in trillionths", bound * SCALE // 216)
    print("Shell volume error at most 2e-8 gives asymptotic lower bound 5.288451")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path(__file__).with_name("fluxes.json"),
    )
    verify(json.loads(parser.parse_args().certificate.read_text()))
