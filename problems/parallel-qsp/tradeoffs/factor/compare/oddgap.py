"""Choose the best single quota for two fixed, reversed probes.

Positive distances and an even total number of occurrences are assumed.
The selection is complete above the common maximum. A largest odd gap
alone is not a lower bound. The two sorted minima are still required.
"""

from fractions import Fraction as F


def proposal(z, x=-1, y=1):
    """Return the compressed greedy row and matching lift cover, or None.

    z contains exact (real part, squared height, multiplicity) triples.
    No expansion in the degree is needed. See criterion.md for the proof.
    """
    x, y = F(x), F(y)
    n = sum(c for _, _, c in z)
    if n % 2 or x == y:
        return None
    ratios = []
    for a, h, _ in z:
        u, v = (x - a) ** 2 + h, (y - a) ** 2 + h
        if u <= 0 or v <= 0:
            return None
        ratios.append(u / v)
    order = sorted(range(len(z)), key=ratios.__getitem__)
    best = F(1)
    split = None
    size = 0
    for j in range(1, len(order)):
        size += z[order[j - 1]][2]
        if size % 2:
            gap = ratios[order[j]] / ratios[order[j - 1]]
            if gap > best:
                best = gap
                split = j, size // 2
    if split is None:
        return None
    j, quota = split
    row = [0] * len(z)
    for group, want in [(order[:j], quota), (order[j:], n // 2 - quota)]:
        for i in group:
            row[i] = min(want, z[i][2])
            want -= row[i]
        if want:
            raise ValueError("wrong group capacity")
    cover = {
        "group": sorted(order[:j]),
        "cut": quota,
        "trees": [[str(x), str(y)], [str(y), str(x)]],
    }
    return tuple(row), cover
