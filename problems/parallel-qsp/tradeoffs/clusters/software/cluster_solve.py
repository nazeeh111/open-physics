"""Allocate rational real roots with large multiplicities.

Keep the two most numerous sites free for a convex allocation. With --search
try all distributions of the other sites, up to a finite work limit. Only
the separate interval checker determines if the resulting choice is optimal.
"""

from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path

from cluster_check import OMITTED, Input, Logs, assess, dump, load


def stationary(data, row):
    """Find integral brackets for every gap, by monotone bisection."""
    factors = [(z, count) for z, count in zip(data.points, row) if count > 0]
    scale = data.scale
    inside = sorted(z for z, _ in factors if -scale < z < scale)

    def sign(t, pole):
        num, den = 0, 1
        for z, count in factors:
            if z == t:
                return pole
            num, den = num * (t - z) + count * den, den * (t - z)
        if den < 0:
            num = -num
        return (num > 0) - (num < 0)

    out = []
    for lo, hi in zip([-scale] + inside, inside + [scale]):
        if sign(lo, 1) <= 0:
            hi = lo
        elif sign(hi, -1) >= 0:
            lo = hi
        else:
            while hi - lo > 1:
                mid = (hi + lo) // 2
                if sign(mid, 0) > 0:
                    lo = mid
                else:
                    hi = mid
        out.append([lo, hi])
    return out


def cyclic(data):
    cols = []
    j = 0
    for count in data.full:
        n, r = divmod(count, data.k)
        col = [n] * data.k
        for h in range(r):
            col[(j + h) % data.k] += 1
        cols.append(col)
        j = (j + r) % data.k
    return tuple(zip(*cols))


def enumerate_tables(data):
    """Enumerate weakly ordered rows, keeping residual capacities feasible."""
    data.budget()
    rows = [()] * data.k

    def add_site(i):
        if i == len(data.rare):
            yield tuple(rows)
            return

        def extend(j, remaining):
            if j == data.k:
                if remaining == 0:
                    yield from add_site(i + 1)
                return
            old = rows[j]
            start = 0
            if j > 0 and old == rows[j - 1][:-1]:
                start = rows[j - 1][-1]
            stop = min(remaining, data.q - sum(old))
            if j + 1 == data.k:
                start = max(start, remaining)
            for count in range(start, stop + 1):
                rows[j] = old + (count,)
                yield from extend(j + 1, remaining - count)
            rows[j] = old

        yield from extend(0, data.full[data.rare[i]])

    yield from add_site(0)


def allocate(data, rare, estimate):
    """Select prefixes of the marginal-cost arrays.

    With exact comparisons these are the cheapest required increments.
    Here approximations propose the split and the verifier bounds its loss.
    """
    if data.r == 1:
        return ((data.q,),) * data.k
    a, b = data.common
    room = [data.q - sum(other) for other in rare]
    counts = [0] * data.k

    def row(j, h):
        u = [0] * data.r
        u[a], u[b] = room[j] - h, h
        for i, m in zip(data.rare, rare[j], strict=True):
            u[i] = m
        return tuple(u)

    remaining = data.full[b]
    while remaining:
        active = [j for j in range(data.k) if room[j] > counts[j]]
        step = max(1, remaining // len(active))
        tests = []
        for j in active:
            t = min(counts[j] + step, room[j])
            value = estimate(row(j, t)) - estimate(row(j, t - 1))
            tests.append((value, j, t))
        _, j, t = min(tests)
        remaining -= t - counts[j]
        counts[j] = t
    return tuple(row(j, counts[j]) for j in range(data.k))


def solve(problem, search=False, plans=OMITTED):
    data = Input(problem)
    if search:
        data.budget()
    if plans is OMITTED:
        plans = {}
    candidates = data.comparisons(plans)
    candidates["cyclic"] = cyclic(data)
    rare = [tuple(row[i] for i in data.rare) for row in candidates["cyclic"]]

    logs = Logs(data.precision)

    @lru_cache(maxsize=8192)
    def logdistance(d):
        return logs.ratio(d, data.scale)[0]

    @lru_cache(maxsize=16384)
    def estimate(row):
        # A lower estimate at the left end of each stationary bracket.
        return max(
            sum(count * logdistance(abs(t - z)) for z, count in zip(data.points, row) if count)
            for t, _ in stationary(data, row)
        )

    candidates["rebalanced"] = allocate(data, rare, estimate)
    solutions = (
        [allocate(data, t, estimate) for t in enumerate_tables(data)] if search else None
    )

    needed = {data.full}
    for rows in candidates.values():
        needed.update(rows)
    for rows in solutions or []:
        needed.update(rows)
        if data.r == 1:
            continue
        a, b = data.common
        for row in rows:
            for out, inc in ((a, b), (b, a)):
                if row[out] and row[inc] < data.full[inc]:
                    neighbor = list(row)
                    neighbor[out] -= 1
                    neighbor[inc] += 1
                    needed.add(tuple(neighbor))

    def array(rows):
        return [list(row) for row in rows]

    witness = {
        "plans": {name: array(rows) for name, rows in candidates.items()},
        "search": None if solutions is None else [array(rows) for rows in solutions],
        "peaks": [[list(row), stationary(data, row)] for row in sorted(needed)],
    }
    report = assess(problem, witness, search, plans)
    return {"problem": problem, "witness": witness, "report": report}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path, help="fresh certificate path")
    parser.add_argument("--plans", type=Path, help="optional named plans to compare")
    parser.add_argument("--search", action="store_true", help="enumerate all other sites")
    args = parser.parse_args()
    try:
        record = solve(
            load(args.input),
            args.search,
            load(args.plans) if args.plans is not None else OMITTED,
        )
        with args.output.open("x") as f:
            f.write(dump(record))
    except (ValueError, OSError, ZeroDivisionError) as err:
        parser.error(str(err))
    print(dump(record["report"]), end="")


if __name__ == "__main__":
    main()
