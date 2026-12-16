"""Finite transfer controls for simultaneous disjoint windows."""
from itertools import product
from fractions import Fraction


def cycle_coloring(period, width):
    colors = []
    for i in range(period):
        used = {c for j, c in enumerate(colors)
                if min(i - j, period - i + j) <= width}
        colors.append(min(set(range(2 * width + 1)) - used))
    return colors


checks = 0
for period in range(4, 40):
    for width in range(1, period):
        colors = cycle_coloring(period, width)
        assert len(set(colors)) <= 2 * width + 1
        for v in set(colors):
            marks = set()
            for start, color in enumerate(colors):
                if v != color:
                    continue
                window = {(start + t) % period for t in range(width + 1)}
                assert marks.isdisjoint(window)
                marks.update(window)
            checks += 1


def spin(a):
    return 1 if a == 1 else 3


def window_law(period, windows, fix=False, omit=False):
    # Each slice has two parallel links; their product is gauge invariant.
    # The relative sign between the two advancing frames is one free sign.
    times = set.union(*({(start + t) % period for t in range(width)}
                       for start, width, _ in windows))
    masks = [0] * (1 << len(windows))
    for spins in product((-1, 1), repeat=2 * period):
        x = tuple(zip(spins[::2], spins[1::2]))
        slice_weight = 1
        for a, b in x:
            slice_weight *= spin(a * b)
        for g in product(*([(1,) if fix and j in times else (-1, 1)
                            for j in range(period)])):
            cost = slice_weight
            for j in range(period):
                for l in range(2):
                    cost *= spin(x[j][l]*g[j]*x[(j+1) % period][l])
            mask = 0
            for start, width, link in windows:
                f = x[start][link] * x[(start + width) % period][link]
                if not omit:
                    for t in range(width):
                        f *= g[(start+t) % period]
                mask = 2*mask + (f < 0)
            masks[mask] += cost
    return tuple(Fraction(a, sum(masks)) for a in masks)


cases = [(4, [(0, 1, 0), (2, 1, 0)]),
         (4, [(3, 1, 0), (1, 1, 1)]),
         (5, [(4, 2, 1), (2, 1, 0)]),
         (5, [(0, 1, 0), (0, 1, 1), (2, 2, 0)])]
for period, windows in cases:
    true = window_law(period, windows)
    assert true == window_law(period, windows, fix=True)
    assert true != window_law(period, windows, omit=True)
print(checks, "disjoint color classes,", len(cases),
      "exact two-link laws and the same number of frame omissions detected.")
