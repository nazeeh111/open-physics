"""Propose group counts and enclose the optimum using up to four point pairs.

Use --exact to require optimality of the actual assignment. Without this flag
the counts can be certified even if a different row within the groups is better.

The numerical search proposes counts and probes. The reader alone accepts
a proof. If the projected tests do not separate the answer this command
can stop inconclusively and will not publish a new proof.
"""

from argparse import ArgumentParser
from decimal import Decimal as D
from decimal import localcontext
from functools import lru_cache
from pathlib import Path

from packet_peaks import localize
from packet_planes_check import verify
from profiles_check import parse
from solve import save
from verify import integer, read, require


def scale_add(x, t, y):
    return x[0] + t * y[0], x[1] + t * y[1]


def triple(x):
    return x[0], x[1], -sum(x)


def ceilings(base, step, limits):
    # All integer indices such that base + 2 * j * step obeys the caps.
    low, high = -4 * sum(limits), 4 * sum(limits)
    for a, u, m in zip(triple(base), triple(step), limits, strict=True):
        if not u:
            if abs(a) > m:
                return 1, 0
            continue
        if u < 0:
            a, u = -a, -u
        low = max(low, -((m + a) // (2 * u)))
        high = min(high, (m - a) // (2 * u))
    return low, high


def valley(value, lo, hi):
    """Find an integer minimum of a convex sequence by exponential bracketing."""
    if hi <= lo:
        return lo

    def down(i):
        return value(i + 1) < value(i)

    i = max(lo, min(hi, 0))
    if i < hi and down(i):
        a, b = i + 1, min(hi, i + 2)
        while b < hi and down(b):
            a, b = b + 1, min(hi, i + 2 * (b - i))
    elif i > lo and not down(i - 1):
        a, b = max(lo, i - 2), i - 1
        while a > lo and not down(a - 1):
            a, b = max(lo, i - 2 * (i - a)), a - 1
    else:
        return i
    while a < b:
        mid = (a + b) // 2
        if down(mid):
            a = mid + 1
        else:
            b = mid
    return a


def walk(limits, value):
    """The point and nearby bases on the last adjacent line."""
    m, l, h = limits
    u = (m % 2, l % 2)
    require(u != (0, 0), "even group counts give no primitive direction")
    if sum(u) > h:
        u = (1, -1)
    base = scale_add(u, 2, (0, 1) if u[0] else (-1, 0))
    for t in range(3 + 2 * sum(limits).bit_length()):
        lo, hi = ceilings(base, u, limits)
        if lo > hi:
            j = lo
        else:

            def at(j, u=u, base=base):
                return value(scale_add(base, 2 * j, u))

            j = valley(at, lo, hi)
            point = scale_add(base, 2 * j, u)
            if value(point) < value(u):
                old = u
                base, u = (-old[0], -old[1]), point
                for sign in (1, -1):
                    direction = scale_add(point, sign, old)
                    half = (direction[0] // 2, direction[1] // 2)
                    _, end = ceilings(point, half, limits)
                    if end < 1 or value(scale_add(point, 1, direction)) >= value(point):
                        continue

                    def along(j, point=point, direction=direction):
                        return value(scale_add(point, j, direction))

                    jump = valley(along, 0, end)
                    require(jump >= 1, "inconsistent line search")
                    u = scale_add(point, jump, direction)
                    base = tuple(
                        sign * (a - b) for a, b in zip(u, direction, strict=True)
                    )
                    break
                continue
        return u, base, j, t
    raise ArithmeticError("no convergence at working precision")


def proposed(spec, bits=None, stats=None):
    data = parse(spec["types"])
    k = integer(spec["k"], 2)
    labels = [0 if 2 * abs(x) <= 1 else (1 if x > 0 else -1) for x, _, _ in data]
    ids = {g: [i for i, j in enumerate(labels) if j == g] for g in (0, 1, -1)}
    sizes = {g: sum(data[i][2] for i in cols) for g, cols in ids.items()}
    n = sum(sizes.values())
    require(k == 2 and n % 2 == 0, "use two full bins")
    p = max(88, n.bit_length() + 64) if bits is None else integer(bits, 24)
    require(n.bit_length() + 16 <= p <= 512, "working precision")
    grid = 1 << (p + 3 * n.bit_length() + 6)
    groups = [ids[j] for j in (-1, 1, 0)]
    labels = [0] * len(data)
    for j, g in enumerate(groups):
        for i in g:
            labels[i] = j
    totals = tuple(sizes[j] for j in (-1, 1, 0))
    m, l, h = totals
    counts = tuple(z[2] for z in data)
    require(n // 2 > m + l, "positive background needed for proposals")

    def demand(u):
        return [(a + b) // 2 for a, b in zip(totals, triple(u), strict=True)]

    def stationary(a, r, s, h):
        if not r:
            return h * a.ln() + s * D(2).ln(), D(0)
        b = 2 * h + r * (a + 2) + s * a
        t = 4 * r * a / (b + (b * b - 8 * a * r * (r + s + h)).sqrt())
        return r * t.ln() + s * (2 - t).ln() + h * (a - t).ln(), t

    with localcontext() as ctx:
        ctx.prec = grid.bit_length() // 3 + 40
        center = sum(data[i][0] * data[i][2] for i in groups[2]) / h
        c = D(center.numerator) / D(center.denominator)

        @lru_cache(None)
        def points(u):
            r, s, z = demand(u)
            a, t = stationary(1 + c, r, s, z)
            b, v = stationary(1 - c, s, r, z)
            return sorted(
                ((a, int((t - 1) * grid)), (b, int((1 - v) * grid))), reverse=True
            )

        def negative(u):
            return -u[0], -u[1]

        def objective(u):
            return points(u)[0][0] + points(negative(u))[0][0]

        u, base, mid, steps = walk(totals, objective)
        if stats is not None:
            stats.update(steps=steps, search_rows=points.cache_info().currsize)
        # The reader checks every integer budget and probe independently.
        banned = {
            int(x * grid)
            for x, height, _ in data
            if not height and (x * grid).denominator == 1
        }

        def avoid(x):
            y = x
            while y in banned:
                y -= 1
            if y < -grid:
                y = x
                while y in banned:
                    y += 1
            return y

        def candidates(w):
            for _, x in points(w):
                for _, y in points(negative(w)):
                    yield [avoid(x), avoid(y)]

        @lru_cache(2048)
        def scores(x):
            out = []
            for a, t, _ in data:
                q = (x - a * grid) ** 2 + t * grid**2
                out.append((D(q.numerator) / D(q.denominator)).ln())
            return out

        def cheapest(w, pair):
            a, b = map(scores, pair)
            row = [0] * len(counts)
            for group, target in zip(groups, demand(w), strict=True):
                for i in sorted(group, key=lambda j: a[j] - b[j]):
                    row[i] = min(counts[i], target)
                    target -= row[i]
            return tuple(row)

        def opposite(r):
            return tuple(t - x for t, x in zip(counts, r, strict=True))

        def estimate(w, pair):
            a, b = map(scores, pair)
            row = cheapest(w, pair)
            return sum(
                i * x + j * y
                for i, j, x, y in zip(row, opposite(row), a, b, strict=True)
            )

        def valid(w):
            return all(abs(a) <= b for a, b in zip(triple(w), totals, strict=True))

        def probe(w, direction):
            if not valid(w):
                return None
            nxt = scale_add(w, 2, direction)
            allowed = []
            for xy in candidates(w):
                val = estimate(w, xy)
                if not valid(nxt) or estimate(nxt, xy) >= val:
                    allowed.append((val, xy))
            if not allowed:
                raise ValueError("no outward support")
            return max(allowed)[1]

        # Select rows at fixed group totals, then test again at the actual peaks.
        where = {}
        price = localize(data, p, witnesses=where)
        xy = next(candidates(u))
        seen = set()
        for _ in range(5):
            row = cheapest(u, xy)
            if row in seen:
                break
            seen.add(row)
            price(row)
            price(opposite(row))
            xy = [avoid(where[r]) for r in (row, opposite(row))]
        middle = scale_add(u, 2, u)
        anchor = next(candidates(middle)) if valid(middle) else None
        options = []
        failures = []
        for j in (mid, mid - 1, mid + 1, mid - 2):
            a = scale_add(base, 2 * j, u)
            b = scale_add(a, 2, u)
            center = scale_add(a, 1, u)
            basis = [x // 2 for x in center]
            try:
                left = probe(a, negative(u))
                right = probe(b, u)
                doc = {
                    "format": "pqsp-planes-1",
                    "input": spec,
                    "bits": p,
                    "row": list(row),
                    "groups": labels,
                    "basis": basis,
                    "probes": [xy, anchor, left, right],
                }
                report = verify(spec, doc)
                if report["exact_choice"]:
                    return doc
                options.append(doc)
                break
            except ValueError as err:
                failures.append(str(err))
        require(options, "inconclusive tests: " + ", ".join(failures))
        return options[0]


def run(spec, path, bits=None, exact=False):
    if not path.exists():
        doc = proposed(spec, bits)
        verify(spec, doc, exact)
        save(doc, path)
    proof = read(path)
    if bits is not None:
        require(proof["bits"] == bits, "different precision")
    return verify(spec, proof, exact)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cli.add_argument("proof", type=Path)
    cli.add_argument("--bits", type=int)
    cli.add_argument(
        "--exact", action="store_true", help="require a proved optimal assignment"
    )
    args = cli.parse_args()
    print(run(read(args.input), args.proof, args.bits, args.exact))
