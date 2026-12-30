"""Deterministic instances for comparing exact two-factor certificates."""

from fractions import Fraction as Q

from packet_batch import CASES, instance, stem, tuning
from packet_reference import cases

# List size, left and right counts, cap on distinct sites in *each* group.
MIXED = [
    (64, 3, 2, 2),
    (256, 11, 2, 2),
    (2048, 9, 2, 2),
    (1024, 33, 8, 3),
    (131072, 33, 8, 16),
    (2**21, 1024, 3, 40),
    (2**40, 1482911, 4121, 6),
    (64, 5, 2, None),
    (128, 7, 4, None),
    (256, 11, 2, None),
    (512, 11, 2, None),
    (1024, 33, 8, None),
    (2048, 9, 2, None),
]


def distinct(n, m, l, d=None):
    """Perturb every group with a deterministic two-coordinate offset."""
    c = tuning(n, m, l)
    z = []
    for point, a in [(c, n - m - l), (-1, m), (1, l)]:
        r = a if d is None else min(a, d)
        for j in range(r):
            dx = Q(2 * j + 1 - r, n * r << 12)
            dy = Q(1 + (17 * j + 9) % r, n * r << 14)
            z.append([str(point + dx), str(dy**2), (a + j) // r])
    return {"k": 2, "types": z}


def examples():
    for i, p in enumerate(MIXED):
        yield "cloud-" + str(i + 1), distinct(*p)
    # Each case here was also tried with the general packet algorithm.
    for p in CASES:
        if p[0] == 2 and p[-1] > 1:
            yield stem(p), instance(*p)
    for name, spec, _ in cases():
        if spec["k"] == 2:
            yield name, spec
