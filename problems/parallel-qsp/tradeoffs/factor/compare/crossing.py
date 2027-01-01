"""Find a separating quota by changing one selected occurrence at a time.

Use exact rational triples (a, squared height, positive count). The caller
supplies the first slot degree. No integer array has length proportional to
the total multiplicity. See criterion.md for the completeness statement.
"""

from fractions import Fraction as F


def first(lo, hi, above):
    """The inputs bracket a monotone change from false to true."""
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if above(mid):
            hi = mid
        else:
            lo = mid
    return hi


def product(values, powers):
    """Product of rational powers, with one reduction at the end."""
    num = den = 1
    for q, exponent in zip(values, powers, strict=True):
        if exponent:
            a, b = q.numerator, q.denominator
            if exponent < 0:
                exponent = -exponent
                a, b = b, a
            num *= a**exponent
            den *= b**exponent
    return F(num, den)


def crossing(ratios, counts, m):
    """Find the sole candidate quota and the two minimizing rows.

    Returns None if the sorted path never crosses the balance point.
    Nonexistence is conclusive. Existence is tested by complete below.
    """
    n = sum(counts)
    if not 0 < m < n or len(counts) != len(ratios) or min(ratios) <= 0:
        raise ValueError("degree or ratios")
    order = sorted(range(len(counts)), key=ratios.__getitem__)

    def ends(a, b):
        c = [0] * len(counts)
        for i in order:
            if not a:
                break
            c[i] = min(a, counts[i])
            a -= c[i]
        for i in reversed(order):
            if not b:
                break
            d = min(b, counts[i] - c[i])
            c[i] += d
            b -= d
        if a or b:
            raise ArithmeticError("overlapping selections")
        return c

    def high(row):
        return product(ratios, [2 * a - b for a, b in zip(row, counts, strict=True)]) > 1

    if high(ends(m, 0)) or not high(ends(0, m)):
        return None
    j = first(0, m, lambda t: high(ends(m - t, t)))
    d = m - j
    base = ends(d, j - 1)

    def moved(position):
        new = base.copy()
        for i in order:
            if position <= counts[i]:
                new[i] += 1
                return high(new)
            position -= counts[i]
        raise ArithmeticError("invalid position")

    size = first(d + 1, n - j + 1, moved) - 1
    stop = size
    for split, i in enumerate(order, 1):
        stop -= counts[i]
        if stop == 0:
            break
    if stop or not 1 <= split < len(order):
        raise ArithmeticError("transition splits a tie")
    left, right = order[:split], order[split:]

    def fill(a, b, want):
        row = [0] * len(counts)
        for group, remaining in [(a, want), (b, m - want)]:
            for col in group:
                row[col] = min(remaining, counts[col])
                remaining -= row[col]
            if remaining:
                raise ArithmeticError("unfillable quota")
        return tuple(row)

    # U is smallest in the first class at hi, largest in the second at lo.
    hi = fill(left, right, d)
    lo = fill(left[::-1], right[::-1], d + 1)
    return hi, lo, sorted(left), d


def complete(z, m, x=-1, y=1):
    """Find a quota whose two minima exceed both full probe products.

    For endpoint-dominated inputs and endpoint probes this is an exact
    optimum or None. In general compare against the continuous full norm.
    """
    x, y = F(x), F(y)
    a = [(x - t) ** 2 + h for t, h, _ in z]
    b = [(y - t) ** 2 + h for t, h, _ in z]
    if min(a + b) <= 0:
        return None
    counts = [c for _, _, c in z]
    r = [s / t for s, t in zip(a, b, strict=True)]
    found = crossing(r, counts, m)
    if found is None:
        return None
    hi, lo, group, quota = found
    # Normalize by the full squared product at y.
    total = product(r, counts)
    high, low = product(r, hi), total / product(r, lo)
    if min(high, low) <= max(total, F(1)):
        return None
    cover = {
        "group": group,
        "cut": quota,
        "trees": [[str(x), str(y)], [str(y), str(x)]],
    }
    return (hi if high <= low else lo), cover
