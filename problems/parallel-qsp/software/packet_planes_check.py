"""Check group counts and enclose the optimum using up to four point pairs.

Use --exact to require optimality of the actual assignment. Without this flag
the counts can be certified even if a different row within the groups is better.

The proof uses unrestricted roots. The denominator of every probe is fixed
by the requested precision and total multiplicity. No optimizer is imported.
"""

from argparse import ArgumentParser
from math import ceil
from pathlib import Path

from countcuts_check import binary_log
from packet_peaks import localize
from packet_prices import convert, decimal, endpoints
from profiles_check import parse, trinomials
from verify import integer, read, require


def add(x, y, m=1):
    return x[0] + m * y[0], x[1] + m * y[1]


def twice(x):
    return x[0], x[1], -x[0] - x[1]


def vector(a):
    require(type(a) is list and len(a) == 2, "two coordinates")
    return integer(a[0]), integer(a[1])


def inside(t, m):
    return all(abs(a) <= b for a, b in zip(twice(t), m, strict=True))


def clipped(t, s, m):
    """An outward-moving group bound rules out this entire ray."""
    return any(
        (a > b and u >= 0) or (a < -b and u <= 0)
        for a, u, b in zip(twice(t), twice(s), m, strict=True)
    )


def counts(t, m):
    require(inside(t, m), "infeasible group totals")
    values = tuple(a + b for a, b in zip(twice(t), m, strict=True))
    require(all(t % 2 == 0 for t in values), "group parity")
    return tuple(t // 2 for t in values)


def format_data(spec, p):
    require(integer(spec["k"]) == 2, "two factors")
    types = parse(spec["types"])
    sizes = tuple(e[2] for e in types)
    n = sum(sizes)
    require(n % 2 == 0, "even total degree required")
    require(n.bit_length() + 16 <= integer(p, 24) <= 512, "precision")
    grid = 1 << (p + 3 * n.bit_length() + 6)
    quad = endpoints(trinomials(types), grid)
    return types, sizes, n, grid, quad


def groups_of(group, widths, sizes):
    require(type(group) is list and len(group) == len(sizes), "group size")
    require(all(integer(t, 0) < 3 for t in group), "group id")
    g = tuple(tuple(i for i, t in enumerate(group) if t == j) for j in range(3))
    m = tuple(sum(sizes[i] for i in ids) for ids in g)
    require(len(widths) == len(sizes), "first row size")
    require(
        all(integer(a, 0) <= b for a, b in zip(widths, sizes, strict=True)), "row count"
    )
    require(2 * sum(widths) == sum(sizes), "degree")
    u = tuple(2 * sum(widths[i] for i in ids) - t for ids, t in zip(g, m, strict=True))
    return g, m, u[:2]


class Test:
    """A convex lower bound as a function of the three counts."""

    def __init__(self, grid, quad, sizes, p, groups, m, pair):
        x, y = vector(pair)
        require(max(abs(x), abs(y)) <= grid, "probe outside interval")
        self.sizes = sizes
        self.m = m
        self.base = 0
        self.grad = []
        for (a, b, c), t in zip(quad, sizes, strict=True):
            # binary_log rejects zeros. Constant per-column scales cancel.
            u = binary_log((a * x + b) * x + c, p)
            v = binary_log((a * y + b) * y + c, p)
            self.base += v * t
            self.grad.append(u - v)
        self.order = [sorted(group, key=self.grad.__getitem__) for group in groups]

    def lower(self, t):
        score = self.base
        for r, order in zip(counts(t, self.m), self.order, strict=True):
            for i in order:
                a = min(r, self.sizes[i])
                score += a * self.grad[i]
                r -= a
                if r == 0:
                    break
        return score

    def alternative(self, row):
        """Lower bound for every different integer assignment at the same counts."""
        score = self.base + sum(a * b for a, b in zip(row, self.grad, strict=True))
        extra = None
        for order in self.order:
            # Use the first two distinct *indices* that can receive a unit.
            available = [i for i in order if row[i] < self.sizes[i]][:2]
            for i in order:
                if not row[i]:
                    continue
                for j in available:
                    if i == j:
                        continue
                    step = self.grad[j] - self.grad[i]
                    if step < 0:
                        return False, score
                    extra = step if extra is None else min(step, extra)
                    break
        return True, None if extra is None else score + extra


def verify(spec, doc, exact=False):
    require(doc["format"] == "pqsp-planes-1" and doc["input"] == spec, "bound input")
    p = doc["bits"]
    types, sizes, n, grid, quad = format_data(spec, p)
    require(
        integer(doc["input"]["k"]) == 2 and parse(doc["input"]["types"]) == types,
        "types",
    )
    row = doc["row"]
    require(type(row) is list, "first row")
    g, m, u = groups_of(doc["groups"], row, sizes)
    b = vector(doc["basis"])
    require(u[0] * b[1] - u[1] * b[0] == 1, "determinant")
    price = localize(types, p)
    other = tuple(x - y for x, y in zip(sizes, row, strict=True))
    left, right = price(tuple(row)), price(other)
    H = left[1] + right[1]
    full = price(sizes)
    probes = doc["probes"]
    require(type(probes) is list and len(probes) == 4, "four tests")

    def probe(pair):
        return Test(grid, quad, sizes, p, g, m, pair)

    # The line through the origin. Convexity and the incumbent at u
    # continue the lower bound from 3u to every higher odd multiple.
    w = add(u, u, 2)
    if inside(w, m):
        require(probe(probes[1]).lower(w) >= H, "central line")
    else:
        require(probes[1] is None, "superfluous central test")
    # The parallel line with determinant two. Verify both half-lines.
    for sign, pair in zip((-1, 1), probes[2:], strict=True):
        step = sign * u[0], sign * u[1]
        w = add(step, b, 2)
        if clipped(w, step, m):
            require(pair is None, "superfluous ray test")
            continue
        test = probe(pair)
        low = test.lower(w)
        require(low >= H, "adjacent line")
        next_point = add(w, step, 2)
        if inside(next_point, m):
            require(test.lower(next_point) >= low, "wrong ray direction")
    # At the selected counts the alternative must be an integer exchange.
    own = probe(probes[0])
    ok, alt = own.alternative(row)
    proved = ok and (alt is None or alt >= H)
    require(proved or not exact, "allocation not certified optimal")
    bottom = left[0] + right[0]
    if not proved:
        bottom = min(bottom, own.lower(u))
    lower, upper = convert(bottom - full[1], H - full[0], p)
    return {
        "degree": 2 * n,
        "cap": n // 2,
        "types": len(types),
        "direction": list(u),
        "exact_choice": proved,
        "K": [decimal(lower), decimal(upper, True)],
        "trials": [ceil(73780 * w**4) for w in (lower, upper)],
        "probes": sum(pair is not None for pair in probes),
        "squared_log": [max(0, bottom - full[1]), H - full[0]],
        "bits": p,
        "norms": [left, right, full],
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument(
        "--exact", action="store_true", help="require a proved optimal assignment"
    )
    args = parser.parse_args()
    print(verify(read(args.input), read(args.proof), args.exact))
