#!/usr/bin/env python3
"""Construct balanced factors for two endpoint groups and a background strip."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from json import dumps
from pathlib import Path

from countcuts_check import binary_log
from profiles_check import parse
from solve import save
from verify import integer, read, require


def directions(columns):
    """A rational null direction among six columns with five entries."""
    basis = {}
    for i, column in enumerate(columns):
        v = list(map(Q, column))
        b = [Q(int(i == j)) for j in range(len(columns))]
        for pivot, (row, a) in basis.items():
            if v[pivot]:
                c = v[pivot]
                v = [t - c * u for t, u in zip(v, row, strict=True)]
                b = [t - c * u for t, u in zip(b, a, strict=True)]
        for j, t in enumerate(v):
            if t:
                basis[j] = ([u / t for u in v], [u / t for u in b])
                break
        else:
            return b
    raise ValueError("no direction")


def choose(weights, counts, goal):
    h = sum(counts)
    if goal in (0, h):
        return counts[:] if goal else [0] * len(counts)
    x = [Q(u * goal, h) for u in counts]
    a = [int(q) for q in x]
    left = [i for i, v in enumerate(x) if v != a[i]]
    while len(left) > 5:
        part = left[-6:]
        v = directions([weights[i] for i in part])
        step = min(
            (a[i] + int(t > 0) - x[i]) / t for i, t in zip(part, v, strict=True) if t
        )
        for i, t in zip(part, v, strict=True):
            x[i] += step * t
        left[-6:] = [i for i in part if x[i].denominator != 1]
    out = list(map(int, x))
    d = goal - sum(out)
    require(0 <= d <= len(left), "final rounding")
    for i in sorted(left, key=lambda i: x[i] - out[i], reverse=True)[:d]:
        out[i] += 1
    return out


def round_rows(weights, counts, loads):
    require(sum(counts) == sum(loads) and min(loads) >= 0, "bad loads")
    bins = [[0] * len(counts) for _ in loads]

    def visit(m, indices):
        if not indices:
            return
        if len(indices) == 1:
            bins[indices[0]] = m
            return
        # Any part bigger than two thirds will be a single bin.
        s = sum(m)
        j = max(indices, key=loads.__getitem__)
        if 3 * loads[j] >= s:
            left = [j]
            right = [i for i in indices if i != j]
        else:
            u = 0
            t = 0
            while 3 * t < s:
                t += loads[indices[u]]
                u += 1
            left, right = indices[:u], indices[u:]
        a = choose(weights, m, sum(loads[i] for i in left))
        visit(a, left)
        visit([x - y for x, y in zip(m, a, strict=True)], right)

    visit(counts, [i for i, l in enumerate(loads) if l])
    return bins


def dist(z, x):
    return (z[0] - x) ** 2 + z[1]


def slope(z, e, t):
    return (t - 1 + e * z[0]) / dist(z, e * (1 - t))


def peak(types, e, n0, a, k, n):
    v = Q(max(k, a), n0)
    if a < k:
        return v
    lo, hi = v / 4, 4 * v
    while 100 * n * (hi - lo) > v:
        m = (lo + hi) / 2
        if sum(z[2] * slope(z, e, m) for z in types) > 0:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def even(n, k):
    return [(n + j) // k for j in range(k)]


def classify(spec):
    k = integer(spec["k"], 2)
    raw = spec["types"]
    require(
        type(raw) is list and all(type(a) is list and len(a) == 3 for a in raw), "types"
    )
    data = parse(raw)
    labels = [0 if abs(x) <= Q(1, 4) else (-1 if x < 0 else 1) for x, h, u in data]
    groups = {g: [i for i, v in enumerate(labels) if v == g] for g in (0, -1, 1)}
    sums = {g: sum(data[i][2] for i in ids) for g, ids in groups.items()}
    n = sum(sums.values())
    strength = sum((Q(data[i][2], 1 + data[i][1]) for i in groups[0]), Q(0))
    require(1024 * max(k, sums[-1], sums[1]) <= strength, "small background")
    for e in (-1, 1):
        for i in groups[e]:
            require(
                dist(data[i], e) <= (max(k, sums[e]) / (128 * strength)) ** 2,
                "outside end disk",
            )
    return data, k, n, groups, sums, strength


def allocate(spec, opposite=False):
    data, k, n, groups, m, N = classify(spec)
    t = {e: peak(data, e, N, m[e], k, n) for e in (-1, 1)}
    p = max(48, n.bit_length() + 15)

    def contrast(z):
        x = dist(z, t[-1] - 1) / dist(z, 1 - t[1])
        # The statistic is twice the binary log ratio, in integer units.
        return binary_log(x.numerator, p) - binary_log(x.denominator, p)

    D = list(map(contrast, data))
    if opposite:
        return reverse_load(data, k, n, D)
    large = -1 if m[-1] >= m[1] else 1
    loads = {-large: even(m[-large], k)}
    if not m[-large]:
        loads[large] = even(m[large], k)
    else:
        avg = {
            g: Q(sum(D[i] * data[i][2] for i in ids), m[g]) for g, ids in groups.items()
        }
        a = abs(avg[large] - avg[0])
        b = abs(avg[-large] - avg[0])
        v = min(b / a, Q(max(k, m[large]), max(k, m[-large])))
        targets = [Q(m[large], k) + v * (r - Q(m[-large], k)) for r in loads[-large]]
        c = list(map(int, targets))
        for i in sorted(range(k), key=lambda i: targets[i] - c[i], reverse=True)[
            : m[large] - sum(c)
        ]:
            c[i] += 1
        loads[large] = c
    loads[0] = [
        u - v - w for u, v, w in zip(even(n, k), loads[-1], loads[1], strict=True)
    ]
    rows = [[0] * len(data) for _ in range(k)]
    for g, ids in groups.items():
        cols = [
            (
                1,
                D[i],
                Q(1, 1 + data[i][1]) if g == 0 else 0,
                slope(data[i], -1, t[-1]),
                slope(data[i], 1, t[1]),
            )
            for i in ids
        ]
        block = round_rows(cols, [data[i][2] for i in ids], loads[g])
        for row, y in zip(rows, block, strict=True):
            for i, c in zip(ids, y, strict=True):
                row[i] = c
    return rows


def cyclic(spec):
    """One cyclic assignment in input order, keeping multiplicities compressed."""
    types = parse(spec["types"])
    k = integer(spec["k"], 2)
    rows = [[] for _ in range(k)]
    start = 0
    for _, _, m in types:
        a, b = divmod(m, k)
        for j in range(k):
            rows[j].append(a + int((j - start) % k < b))
        start = (start + b) % k
    return rows


def reverse_load(data, k, n, D):
    """Opposite loads for consecutive sorted blocks at the same two test points."""
    groups = [[0] * len(data) for _ in range(k)]
    loads = [0] * k
    block = []
    stream = [(d, j, x[2]) for j, (d, x) in enumerate(zip(D, data, strict=True))]
    # A dummy is the constant 1 at both tests.
    stream.append((0, -1, (-n) % k))
    for d, j, count in sorted(stream, reverse=True):
        while count:
            if not block and count >= k:
                u, count = divmod(count, k)
                if j >= 0:
                    for i in range(k):
                        loads[i] += u * d
                        groups[i][j] += u
            else:
                size = min(k - len(block), count)
                block.extend([(d, j)] * size)
                count -= size
                if len(block) == k:
                    for index, (value, column) in zip(
                        sorted(range(k), key=loads.__getitem__), block, strict=True
                    ):
                        if column >= 0:
                            groups[index][column] += 1
                            loads[index] += value
                    block = []
    require(not block, "incomplete block")
    return groups


def propose(spec):
    return {
        "format": "pqsp-packets-1",
        "input": spec,
        "balanced": allocate(spec),
        "cyclic": cyclic(spec),
        "opposite": allocate(spec, True),
    }


def identical(a, b):
    return dumps(a, sort_keys=True) == dumps(b, sort_keys=True)


def generate(task, path):
    from packet_prices import verify

    proposed = propose(task)
    if path.exists():
        doc = read(path)
        require(identical(doc, proposed), "existing assignment differs from producer")
        return verify(doc, task)
    verify(proposed, task)
    save(proposed, path)
    saved = read(path)
    require(identical(proposed, saved), "changed after saving")
    return verify(saved, task)


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("input", type=Path)
    a.add_argument("output", type=Path)
    args = a.parse_args()
    task = read(args.input)
    print(generate(task, args.output))
