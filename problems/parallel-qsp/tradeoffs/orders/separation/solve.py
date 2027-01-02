"""Construct exact-sized groups and emit a verified sparse-disk certificate."""
import argparse
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as Q
from itertools import groupby
from math import isqrt
from pathlib import Path

from verify import encode, prove, read_case


def _word(sizes):
    """Interleave compulsory and optional entries half a turn apart."""
    m, g = min(sizes), len(sizes)
    for r in range(1, m+1):
        for j in range(g):
            yield j
            i = (j-g//2) % g
            a = sizes[i]-m
            if (a*r)//m > (a*(r-1))//m:
                yield i


def _marked(points, g):
    """Count each rectangle in the sweep of nondecreasing height."""
    if g <= 2:
        return []
    coords = [x for x, _ in groupby(sorted(x for x, _ in points))]
    tree = [0] * (len(coords)+1)

    def count(j):
        total = 0
        while j > 0:
            total += tree[j]
            j -= j & -j
        return total

    def boundary(x, h2, right):
        lo, hi = 0, len(coords)
        while lo < hi:
            m = (lo+hi)//2
            d = coords[m]-x
            if right:
                before = d <= 0 or 4*d*d <= 9*h2
            else:
                before = d < 0 and 4*d*d > 9*h2
            if before:
                lo = m+1
            else:
                hi = m
        return lo

    order = sorted(range(len(points)), key=lambda i: points[i][1])
    marked = []
    for h2, batch in groupby(order, key=lambda i: points[i][1]):
        ids = list(batch)
        for i in ids:
            j = 1 + bisect_left(coords, points[i][0])
            while j < len(tree):
                tree[j] += 1
                j += j & -j
        for i in ids:
            x = points[i][0]
            if x*x+h2 <= 10000:
                num = count(boundary(x, h2, True))-count(boundary(x, h2, False))
                if 2*num < g:
                    marked.append(i)
    return sorted(marked, key=lambda i: (points[i][0], i))


def _chart(x, y2):
    r2 = x*x+y2
    if r2 <= 10000:
        return 0, (x+128)/256, y2/65536
    return 1, (1+x/r2)/2, y2/(4*r2*r2)


def _truncated(p, depth):
    """Exact floor of both coordinates times 2**depth, using squared y."""
    _, x, y2 = p
    return x.numerator*(1 << depth)//x.denominator, isqrt(
        (y2.numerator << (2*depth))//y2.denominator
    )


def _tree(points):
    """Stop when each occupied cell consists of one distinct location."""
    P = [_chart(*p) for p in points]
    unique = [p for p, _ in groupby(sorted(P))]
    D = 0
    while True:
        keys = sorted((p[0], *_truncated(p, D)) for p in unique)
        if not any(a == b for a, b in zip(keys, keys[1:])):
            break
        D += 1
    guard = (16*len(P)).bit_length()
    cells, columns = [], []
    for p in P:
        a, b = _truncated(p, D+guard)
        cells.append((p[0], a >> guard, b >> guard))
        # The same scale is used for all columns, so integers suffice.
        columns.append((1, a, b, a*a, a*b, b*b))
    return cells, columns


def _null(indices, columns):
    """A null direction on at most seven rows, using exact elimination."""
    basis = {}
    for j, i in enumerate(indices):
        v = list(map(Q, columns[i]))
        coeff = [Q(int(k == j)) for k in range(7)]
        for p, (w, rep) in sorted(basis.items()):
            if v[p]:
                c = v[p]
                v = [a-c*b for a, b in zip(v, w)]
                coeff = [a-c*b for a, b in zip(coeff, rep)]
        if not any(v):
            return [(i, c) for i, c in zip(indices, coeff) if c]
        p = next(k for k in range(6) if v[k])
        d = v[p]
        basis[p] = [x/d for x in v], [x/d for x in coeff]
    raise ArithmeticError("seven columns cannot be independent")


def _split(ids, target, cells, cols):
    """Dyadic moment rounding to one prescribed count."""
    initial = Q(target, len(ids))
    w = dict.fromkeys(ids, initial)
    level = defaultdict(list)
    for i in ids:
        level[cells[i]].append(i)
    top = []
    while level:
        coarser = defaultdict(list)
        for (ch, x, y), items in level.items():
            fractional = []
            for i in items:
                fractional.append(i)
                if len(fractional) == 7:
                    direction = _null(fractional, cols)
                    dist = min(((1-w[k])/d if d > 0 else -w[k]/d)
                               for k, d in direction)
                    for k, d in direction:
                        w[k] += dist*d
                    fractional = [k for k in fractional if 0 < w[k] < 1]
            if fractional:
                coarser[ch, x//2, y//2].extend(fractional)
        # With at most one remaining cell per chart, each ancestor
        # already has at most six fractional rows.
        if len(level) == len({key[0] for key in level}):
            top = [k for batch in coarser.values() for k in batch]
            break
        level = coarser
    left = {i for i in ids if w[i] == 1}
    remaining = target-len(left)
    if remaining < 0 or remaining > len(top):
        raise ArithmeticError("invalid split residual")
    left.update(top[:remaining])
    return [i for i in ids if i in left], [i for i in ids if i not in left]


def _bisect(ids, groups, quotas, cells, columns, labels):
    if not ids:
        return
    if len(groups) == 1:
        for i in ids:
            labels[i] = groups[0]
        return
    chosen = max(groups, key=lambda j: quotas[j])
    if 3*quotas[chosen] >= len(ids):
        left = [chosen]
    else:
        left = []
        total = 0
        for j in groups:
            left.append(j)
            total += quotas[j]
            if 3*total >= len(ids):
                break
    chosen_set = set(left)
    right = [j for j in groups if j not in chosen_set]
    first, second = _split(ids, sum(quotas[j] for j in left), cells, columns)
    _bisect(first, left, quotas, cells, columns, labels)
    _bisect(second, right, quotas, cells, columns, labels)


def _partition(points, sizes):
    """Assign zero-based labels to the validated occurrence list."""
    quotas = list(sizes)
    labels = [None]*len(points)
    for i, j in zip(_marked(points, len(sizes)), _word(sizes)):
        labels[i] = j
        quotas[j] -= 1
    ids = [i for i, label in enumerate(labels) if label is None]
    if ids:
        cells, cols = _tree(points)
        _bisect(ids, [j for j, a in enumerate(quotas) if a], quotas, cells, cols, labels)
    return labels


def solve(raw):
    points, sizes, digest = read_case(raw)
    labels = _partition(points, sizes)
    proof = prove(points, sizes, labels)
    result = {"format": "sparse-disk-1", "input_sha256": digest,
              "labels": labels, "proof": proof}
    return (encode(result)+"\n").encode("ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    args = parser.parse_args()
    try:
        record = solve(args.case.read_bytes())
    except (OSError, ValueError, ArithmeticError, RecursionError) as exc:
        parser.error(str(exc))
    print(record.decode("ascii"), end="")
