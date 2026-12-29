"""Construct prescribed factors from angular coordinates, measured in units of pi.

allocate() takes one rational angular coordinate per root of the base
polynomial, with repeats allowed. For a complex angle use its real part,
folded into [0,1]. The CLI makes certificates for Chebyshev powers.
"""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from cheb_power import peaks, propose
from load_check import check, parameters
from solve import save
from verify import read, require


def walk(angles, target):
    """Track both the count discrepancy and its integral over the angles."""
    n = len(angles)
    tau = Q(target, n)
    steps = []
    error = area = Q(0)
    for j, x in enumerate(angles):
        gap = (angles[j + 1] if j + 1 < n else 1) - x
        options = [u for u in (0, 1) if abs(error + u - tau) < 1]
        # Among reachable roundings choose the smaller integrated error.
        # At a repeated angle use the sign of the accumulated error.
        take = min(
            options,
            key=lambda u: (
                abs(area + (error + u - tau) * gap),
                abs(error + u - tau) if gap else 0,
                int(u == int(area > 0)),
            ),
        )
        error += take - tau
        area += error * gap
        steps.append(take)
    require(error == 0, "walk did not close")
    return steps


def sparse(angles, target):
    """Pick actual neighbors of the midpoint grid. Control the partial sums."""
    shift = 0
    take = [0] * len(angles)
    for j in range(target):
        ideal = Q(2 * j + 1, 2 * target)
        pos = bisect_left(angles, ideal)
        if angles[pos] != ideal and shift > 0:
            pos -= 1
        require(0 <= pos < len(angles) and not take[pos], "overlapping windows")
        shift += angles[pos] - ideal
        take[pos] = 1
    return take


def divide(angles, slots):
    """One copy, in increasing angular order. Each slot is (degree, thread)."""
    cuts = [(list(range(len(angles))), sorted(slots, reverse=True))]
    while cuts:
        indices, parts = cuts.pop()
        if len(parts) == 1:
            size, worker = parts[0]
            require(len(indices) == size, "wrong leaf degree")
            yield worker, indices
            continue
        n = len(indices)
        stop, total = 0, 0
        while 3 * total < n:
            total += parts[stop][0]
            stop += 1
        current = [angles[i] for i in indices]
        gap = max(r - l for l, r in pairwise([0, *current, 1]))
        # Give the smaller, continuing part a fresh grid when it is sparse.
        if 3 * total > 2 * n and 8 * gap * (n - total) <= 1:
            choose = [1 - s for s in sparse(current, n - total)]
        else:
            choose = walk(current, total)
        left = [j for j, t in zip(indices, choose) if t]
        right = [j for j, t in zip(indices, choose) if not t]
        cuts.append((left, parts[:stop]))
        cuts.append((right, parts[stop:]))


def rows(m, remain):
    """Minimize the exact product of split ratios over the allowed offsets."""
    q = sum(remain) // m
    seq = sorted(((s, i) for i, s in enumerate(remain)), reverse=True)
    if q == 1:
        return [seq]

    def choice(t):
        out = [[] for _ in range(q)]
        pos = t
        penalty = Q(1)
        for size, i in seq:
            pending = size
            while pending:
                length = min(pending, m - pos % m)
                out[pos // m % q].append((length, i))
                penalty *= Q(size, length)
                pending -= length
                pos += length
        return penalty, out

    return min(
        (choice(t) for t in range((m + 3) // 4, 3 * m // 4 + 1)),
        key=lambda item: item[0],
    )[1]


def allocate(angles, p, loads):
    """Return one list of root counts for each requested positive load."""
    m = len(angles)
    parameters([m, p, loads])
    require(
        all(type(x) in (int, Q) and 0 <= x <= 1 for x in angles),
        "use integer or Fraction angles in units of pi",
    )
    if m == 1:
        return [[s] for s in loads]
    order = sorted(range(m), key=angles.__getitem__)
    ordered = [angles[i] for i in order]
    # If each load is a whole number of copies, finish immediately.
    if all(s % m == 0 for s in loads):
        return [[s // m] * m for s in loads]
    # Exact two-thread case. T_l divides T_m for an odd quotient.
    if len(loads) == 2 and ordered == [Q(2 * j + 1, 2 * m) for j in range(m)]:
        small = min(loads)
        ratio, r = divmod(m, small)
        if not r and ratio % 2:
            unit = [0] * m
            for i in order[ratio // 2 :: ratio]:
                unit[i] = 1
            result = [unit, [p - x for x in unit]]
            return result if loads[0] == small else result[::-1]
    blocks = [max(0, (2 * s - m) // (2 * m)) for s in loads]
    remain = [s - m * r for s, r in zip(loads, blocks)]
    answer = [[r] * m for r in blocks]
    for row in rows(m, remain):
        for worker, ids in divide(ordered, row):
            for k in ids:
                answer[worker][order[k]] += 1
    require(
        list(map(sum, answer)) == loads and all(sum(v) == p for v in zip(*answer)),
        "allocation invariant",
    )
    return answer


def certificate(spec, accuracy=72):
    m, p, loads = parameters(spec)
    angles = [Q(2 * j + 1, 2 * m) for j in range(m)]
    counts = allocate(angles, p, loads)
    ticks = max(64, accuracy) + (m * p).bit_length()
    bits = ticks + 48 + 2 * m.bit_length()
    c, _ = propose(m, bits)
    points = [peaks(c, [2 * i for i in col], bits) for col in counts]
    return {
        "format": "pqsp-angle-1",
        "input": spec,
        "centers": c,
        "counts": counts,
        "ticks": ticks,
        "bits": bits,
        "peaks": points,
    }


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    args = ap.parse_args()
    spec = read(args.input)
    doc = read(args.proof) if args.proof.exists() else certificate(spec)
    result = check(doc, spec)
    if not args.proof.exists():
        save(doc, args.proof)
    print("Achieved cost from", result[0], "to", result[1])
