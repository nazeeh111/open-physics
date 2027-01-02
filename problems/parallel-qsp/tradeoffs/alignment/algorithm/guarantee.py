"""Balanced allocations with a uniform saving at every degree.

For the separate linear-factor log loss L, the returned split satisfies
log K <= L - min(7/20, theta*L), theta = (ceil(n/k)-1)/(n-1).
No logs, root isolation or expansion of the multiplicities are required.
"""
from fractions import Fraction
from math import isqrt

from packet_io import problem, require


def _lower_deficit(ratio):
    """Lower bound for 1-sqrt(ratio) with relative factor 4096/4097."""
    num, den = ratio.numerator << 24, ratio.denominator
    j = isqrt(num // den)
    j += j*j*den < num
    return (1-ratio)*4096 / (4096+j)


def _enough(overlap, minimum_ratio):
    """Test overlap >= (5/6)*(1-sqrt(minimum_ratio)), including equality."""
    left = 1 - Fraction(6, 5)*overlap
    return left <= 0 or left*left <= minimum_ratio


def _cycle(k, counts):
    """Deal a compressed list cyclically, longer packets first."""
    rows = [[0]*len(counts) for _ in range(k)]
    offset = 0
    for i, count in enumerate(counts):
        whole, extra = divmod(count, k)
        for j, row in enumerate(rows):
            row[i] = whole + ((j-offset) % k < extra)
        offset = (offset+extra) % k
    return rows


def _anchor(k, size, counts, ends, ratios, pivot):
    """Take the largest deficit and the strongest opposing occurrences."""
    first = [0]*len(counts)
    first[pivot] = 1
    need = size-1
    target = -ends[pivot]
    # Nonopposing and neutral sites have zero deficit at the target end.
    order = sorted(range(len(counts)), key=lambda i: ratios[i] if ends[i] == target else 1)
    for i in order:
        take = min(need, counts[i]-first[i])
        first[i] += take
        need -= take
        if not need:
            break
    require(not need, "short anchor packet")
    rest = [c-u for c, u in zip(counts, first, strict=True)]
    return [first] + _cycle(k-1, rest)


def _deal(k, counts, weights):
    """Deal descending weights against ascending running sums.

    A row in progress holds (site index, count) runs. An entire block of
    identical rows contributes the same offset to every running sum.
    """
    rows = [[0]*len(counts) for _ in range(k)]
    totals = [Fraction(0)]*k
    common = Fraction(0)
    pending = []
    free = k

    def place():
        labels = iter(sorted(range(k), key=totals.__getitem__))
        for site, count in pending:
            for _ in range(count):  # At most k labels across this boundary row.
                j = next(labels)
                if site is not None:
                    rows[j][site] += 1
                    totals[j] += weights[site]
        pending.clear()

    for i in sorted(range(len(counts)), key=lambda j: -weights[j]):
        count = counts[i]
        if pending:
            take = min(count, free)
            pending.append((i, take))
            count -= take
            free -= take
            if not free:
                place()
                free = k
        whole, extra = divmod(count, k)
        if whole:
            common += whole*weights[i]
            for row in rows:
                row[i] += whole
        if extra:
            pending.append((i, extra))
            free -= extra
    if pending:
        pending.append((None, free))
        pending.sort(key=lambda run: 0 if run[0] is None else -weights[run[0]])
        place()

    # Relabel only after the last row. Dummies never enter the output.
    order = sorted(range(k), key=lambda j: -sum(rows[j]))
    return [rows[j] for j in order], [totals[j]+common for j in order]


def allocate(data):
    """Return (rows, meta) for a packet_io inventory on [-1,1].

    Each row gives one packet, with columns in input order. Metadata
    records the chosen path, zero-based anchor site if applicable, and
    the physical endpoint assigned positive sign in the signed trial.
    """
    k, n, sites = problem(data)
    counts = [m for _, _, m in sites]
    meta = {"path": "singletons", "anchor": None, "positive_end": None}
    if n == k:
        return _cycle(k, counts), meta

    # A negative real part makes -1 unfavorable. Zero means a tie.
    ends = [(a > 0)-(a < 0) for a, _, _ in sites]
    population = {e: 0 for e in (-1, 0, 1)}
    for e, m in zip(ends, counts, strict=True):
        population[e] += m
    if not population[-1] or not population[1]:
        meta["path"] = "common"
        return _cycle(k, counts), meta

    ratios = [((1-abs(a))**2+h)/((1+abs(a))**2+h) for a, h, _ in sites]
    pivot = min(range(len(sites)), key=ratios.__getitem__)
    size = (n+k-1)//k
    if n >= 2*k:
        positive = -1
        if k >= 3 and population[1] > population[-1]:
            positive = 1
        if k == 2 and n % 2 and not population[0] and population[-1] % 2:
            positive = 1
        meta["positive_end"] = positive
        low = [_lower_deficit(r) for r in ratios]
        mass = {-1: Fraction(0), 1: Fraction(0)}
        for e, m, d in zip(ends, counts, low, strict=True):
            if e:
                mass[e] += m*d
        D = min(mass.values())
        weights = [(positive*e*d*D/mass[e] if e else Fraction(0))
                   for e, d in zip(ends, low, strict=True)]
        rows, totals = _deal(k, counts, weights)
        require(sum(totals) == 0, "signed sums did not cancel")
        overlap = D - sum(max(0, v) for v in totals)
        if _enough(overlap, ratios[pivot]):
            meta["path"] = "signed"
            return rows, meta
        meta["path"] = "large"
    else:
        meta["path"] = "short"
    meta["anchor"] = pivot
    return _anchor(k, size, counts, ends, ratios, pivot), meta
