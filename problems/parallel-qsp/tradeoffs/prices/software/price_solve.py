"""Solve a degree-capped polynomial allocation with affine tests and integer splits."""

import os
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import floor, gcd, lcm
from pathlib import Path
from tempfile import NamedTemporaryFile

from lattice import deep_or_levels
from price_check import (
    SCHEMA,
    Model,
    branches,
    cli_limits,
    decode,
    dot,
    dump,
    encoded,
    minus,
    need,
    plain_unit,
    point,
    present,
    read,
    reduced_basis,
    secant,
    unit,
    verify,
)
from small_lp import maximize


def combine(x, a, y, b):
    return tuple(a * u + b * v for u, v in zip(x, y, strict=True))


def slices(node, a, left, right):
    """Force a finite list of equality slices with two exterior branches."""
    if right < left:
        node[:] = ["cut", list(a), right, ["pending"], ["pending"]]
        return
    t = (left + right) // 2
    node[:] = ["fix", list(a), t, ["pending"], ["pending"], ["pending"]]
    if t > left:
        slices(node[3], a, left, t - 1)
    if right > t:
        slices(node[5], a, t + 1, right)


def direction(eq, r):
    """Return a primitive direction for a codimension-one equality set."""
    rows = reduced_basis(a for a, _ in eq)
    if len(rows) != r - 1:
        return None
    v = [Q(0)] * r
    j = next(i for i in range(r) if i not in rows)
    v[j] = Q(1)
    for i in sorted(rows, reverse=True):
        v[i] = -dot(rows[i], v) / rows[i][i]
    scale = lcm(*(u.denominator for u in v))
    return tuple(int(scale * u) for u in v)


def bezout(v):
    """One integer row dual to a primitive integer direction."""
    q = [0] * len(v)
    h = 0
    for i, x in enumerate(v):
        a, b = h, abs(x)
        s, t, p, r = 1, 0, 0, 1
        while b:
            w = a // b
            a, b = b, a - w * b
            s, p = p, s - w * p
            t, r = r, t - w * r
        h = a
        q = [s * val for val in q]
        q[i] = t if x >= 0 else -t
        if h == 1:
            break
    need(dot(q, v) == 1, "primitive vector required")
    return tuple(q)


def finish_line(search, node, eq, x):
    """Reduce the last variable to an integer interval and price its minimum."""
    m = search.m
    step = direction(eq, m.r)
    need(step is not None, "expected a line")
    # A cheap exact certificate at the current choice can be stronger than
    # a sufficiently narrow secant through the LP's neighboring point.
    u = tuple(search.doc["chosen"])
    if not search.margin and all(dot(a, u) == b for a, b in eq) and secant(m, u, step)[1]:
        node[:] = ["line", list(u), list(step)]
        return
    w = bezout(step)
    t = dot(w, x)
    base = combine(x, 1, step, -t)
    for j, b in enumerate(base):
        if b.denominator != 1:
            normal = combine(unit(m.r, j), 1, w, -step[j])
            node[:] = ["cut", list(normal), floor(b), ["pending"], ["pending"]]
            return
    base = tuple(int(b) for b in base)
    lower = []
    upper = []
    for a, b in m.domain + [(minus(unit(m.r, j)), 0) for j in range(m.r)]:
        v = dot(a, step)
        rest = b - dot(a, base)
        if v < 0:
            lower.append(-((-rest) // v))
        elif v > 0:
            upper.append(rest // v)
        else:
            need(rest >= 0, "inconsistent line")
    lo, hi = max(lower), min(upper)
    if lo > hi:
        node[:] = ["cut", list(w), floor(t), ["pending"], ["pending"]]
        return

    def check(j):
        u = combine(base, 1, step, j)
        price, local = secant(m, u, step)
        if local or price >= min(search.best, m.value(u)[1]) - 4 * m.margin * m.n:
            search.sample(u)
            node[:] = ["line", list(u), list(step)]
            return True
        return False

    for j in (floor(t), floor(t) + 1):
        if lo <= j <= hi and check(j):
            return
    # First differences of the true objective are nondecreasing.
    # At most min(k,n) integral rows are nonempty, giving two units per row.
    # Overlapping intervals lose <= 2*m.margin in each adjacent slope
    # by convexity, and every integer span is at most n.
    while lo < hi:
        mid = (lo + hi) // 2
        v = combine(base, 1, step, mid)
        w1 = combine(v, 1, step, 1)
        a, b, *_ = m.value(v)
        c, d, *_ = m.value(w1)
        if b <= c:
            hi = mid
        elif d <= a:
            lo = mid + 1
        else:
            need(check(mid) or check(mid + 1), "unresolved neighbors")
            return
    need(check(lo), "minimum outside line bounds")


def coordinates(m):
    """Yield a spanning set lazily, including the difference of two counts."""
    r, order = m.r, m.order
    for j in range(m.k - 1):

        def entry(i, base=j * m.s):
            return unit(r, base + order[i])

        if m.s >= 3:
            for i in range(m.s - 1, 2, -1):
                yield entry(i)
            yield combine(entry(1), 1, entry(2), -1)
            yield entry(2)
            yield entry(0)
        else:
            for i in reversed(range(m.s)):
                yield entry(i)


def pack(v):
    return [v.numerator, v.denominator]


def round_table(m, x):
    """Round a fractional allocation by alternating around cycles.

    The first k-1 rows are given. The last row is their complement.
    A dummy column accounts for slack and makes all row sums integers.
    """
    table = [list(row) for row in m.rows(x)]
    if m.degrees is None:
        for row in table:
            row.append(m.q - sum(row))
    while True:
        edges = {}
        for i, row in enumerate(table):
            for j, value in enumerate(row):
                if value.denominator != 1:
                    edges.setdefault(i, []).append(m.k + j)
                    edges.setdefault(m.k + j, []).append(i)
        if not edges:
            break
        start = next(iter(edges))
        path = []
        seen = {}
        t = start
        while t not in seen:
            seen[t] = len(path)
            last = path[-1] if path else None
            path.append(t)
            t = next(v for v in edges[t] if v != last)
        cycle = path[seen[t] :] + [t]
        changes = []
        for step, (a, b) in enumerate(zip(cycle[:-1], cycle[1:], strict=True)):
            i, j = min(a, b), max(a, b) - m.k
            sign = 1 if step % 2 == 0 else -1
            v = table[i][j]
            frac = v - floor(v)
            changes.append((i, j, sign, 1 - frac if sign > 0 else frac))
        amount = min(w for _, _, _, w in changes)
        for i, j, sign, _ in changes:
            table[i][j] += sign * amount
    if m.symmetric:
        table.sort(key=lambda row: row[m.anchor])
    return m.row([int(v) for row in table[:-1] for v in row[: m.s]])


def round_row(m, x):
    """Choose a feasible global allocation, possibly outside the current branch."""
    if m.k > 2:
        return round_table(m, x)
    y = list(map(floor, x))
    target = max(m.n - m.q, min(m.q, round(sum(x)))) if m.degrees is None else m.degrees[0]
    count = target - sum(y)
    need(0 <= count <= m.r, "bad fractional degree")
    order = sorted(range(m.r), key=lambda i: x[i] - y[i], reverse=True)
    for i in order[:count]:
        y[i] += 1
    if m.symmetric and 2 * y[m.anchor] > m.m[m.anchor]:
        y = list(m.rows(y)[1])
    return m.row(y)


def dual_node(y, offset):
    scale = lcm(*(v.denominator for v in y if v))
    values = [int(v * scale) for v in y]
    h = gcd(*values)
    need(h > 0 and min(values) >= 0, "bad dual scale")
    return [
        "no",
        [[i if i < offset else offset - 1 - i, w // h] for i, w in enumerate(values) if w],
    ]


def trim(doc):
    """Keep precisely the probe tuples used in a completed proof."""
    replacements = {}
    new = []
    stack = [doc["tree"]]
    while stack:
        node = stack.pop()
        if node[0] == "pending":
            raise ValueError("cannot finalize incomplete tree")
        if node[0] in ("fix", "cut"):
            stack.extend(node[3:])
        elif node[0] == "no":
            for term in node[1]:
                if term[0] < 0:
                    if term[0] not in replacements:
                        new.append(doc["cuts"][-term[0] - 1])
                        replacements[term[0]] = -len(new)
                    term[0] = replacements[term[0]]
    doc["cuts"] = new


class Search:
    def __init__(self, problem, bits=48, doc=None, interval=False):
        m = self.m = Model(problem, bits)
        self.margin = m.margin if interval else 0
        need(type(interval) is bool, "accuracy mode")
        self.directions = None
        self.imported = doc is not None
        self.reopened = self.finished = False
        self.pairs = set()
        self.planes = []
        self.best = None
        if doc is not None:
            report = verify(problem, doc)
            need(doc["interval"] == interval, "different accuracy mode")
            need(doc["bits"] == bits, "different requested precision")
            self.doc = doc
            u = m.row(doc["chosen"])
            self.best = m.value(u)[1]
            for pair in doc["cuts"]:
                pts = tuple(map(point, pair))
                self.pairs.add(pts)
                self.planes.append(m.plane(*pts))
            self.finished = report["complete"]
            return
        self.doc = {
            "schema": SCHEMA,
            "interval": interval,
            "input": problem,
            "bits": bits,
            "chosen": [],
            "cuts": [],
            "tree": ["pending"],
        }
        weights = [Q(d, m.n) for d in m.degrees] if m.degrees is not None else [Q(1, m.k)] * m.k
        if m.degrees is None and m.q >= m.n:
            weights = [Q(0)] * (m.k - 1) + [Q(1)]
        first = round_row(m, [u * w for w in weights[:-1] for u in m.m])
        if plain_unit(m, first):
            self.doc["chosen"] = list(first)
            self.best = m.value(first)[1]
            self.doc["tree"] = ["unit"]
            self.finished = True
            return
        self.sample(first)
        if m.k == 2 and m.degrees is None:
            self.sample(round_row(m, [Q((m.n - m.q) * v, m.n) for v in m.m]))
        # Start with probes from the highest peaks of the whole product.
        pts = m.peak.probes(m.m)
        pts = sorted(pts, key=lambda x: dot(m.peak.values(x, m.b + m.extra), m.m), reverse=True)
        for x in pts[: 6 if m.k == 2 else 3]:
            for y in pts[: 6 if m.k == 2 else 3]:
                if x != y:
                    for i in range(m.k if m.k > 2 else 1):
                        self.add(*(x if i == j else y for j in range(m.k)))

    def add(self, *pts):
        if pts in self.pairs:
            return
        self.pairs.add(pts)
        self.planes.append(self.m.plane(*pts))
        self.doc["cuts"].append([pack(x) for x in pts])

    def sample(self, u):
        _, high, *pts = self.m.value(u)
        if self.best is None or high < self.best:
            self.doc["chosen"] = list(u)
            self.best = high
        # Permuting the tests always gives a lower bound.
        for shift in range(min(self.m.k, 6)):
            self.add(*(pts[shift:] + pts[:shift]))

    def pending(self):
        if self.finished:
            return
        stack = [(self.doc["tree"], self.m.domain, self.m.fixed)]
        while stack:
            node, rows, eq = stack.pop()
            if node[0] == "pending":
                yield node, rows, eq
            if node[0] in ("fix", "cut"):
                parts = list(branches(node, self.m.r))
                for j, ineq, new in reversed(parts):
                    stack.append((node[j], rows + ineq, eq + new))

    def step(self, entry):
        node, rows, eq = entry
        m = self.m
        if plain_unit(m, tuple(self.doc["chosen"])):
            self.doc["tree"] = ["unit"]
            return
        T = ((self.best - self.margin) << m.extra) - 1
        # A final nonnegative variable measures slack to the cost threshold.
        system = [(a + (0,), b) for a, b in rows]
        system.extend((a + (1,), T - c) for a, c in self.planes)
        opt, weights = maximize(system, (0,) * m.r + (1,))
        if opt is None:
            node[:] = dual_node(weights, len(rows))
            return

        x = opt[:-1]
        rank = len(reduced_basis(a for a, _ in eq))
        if rank == m.r:
            for j, c in enumerate(x):
                if c.denominator != 1:
                    node[:] = ["cut", list(unit(m.r, j)), floor(c), ["pending"], ["pending"]]
                    return
            u = m.row(list(map(int, x)))
            self.sample(u)
            node[:] = ["one", list(u)]
            return
        attempt = node[1] if len(node) > 1 else 0
        if attempt < 8:
            node[:] = ["pending", attempt + 1]
            u = round_row(m, x)
            old = self.best
            last = len(self.planes)
            self.sample(u)
            if self.best < old or any(
                dot(a, x) + opt[-1] > T - c for a, c in self.planes[last:]
            ):
                return
        if rank == m.r - 1:
            finish_line(self, node, eq, x)
            return

        # The strict search first tries a small number of cheap coordinate splits.
        # The interval search uses lattice sections directly at every dimension.
        if self.margin or len(rows) - len(m.domain) >= 2 * (rank - len(m.fixed)) + 3:
            actual = rows + [(a, T - c) for a, c in self.planes]
            a, L, H = deep_or_levels(m.r, actual, eq, x)
            if L is not None:
                slices(node, a, L, H)
                return
            old = self.best
            self.sample(a)
            if self.margin or self.best < old or any(dot(c, a) > T - v for c, v in self.planes):
                return
            # In a strict search the deep point can be a minimizer that
            # cannot be excluded. Isolate its level instead.
            x = tuple(map(Q, a))
        directions = coordinates(m) if self.directions is None else self.directions
        for direction in directions:
            if len(reduced_basis([v for v, _ in eq] + [direction])) > rank:
                break
        else:
            raise ValueError("directions failed to span")
        price = dot(x, direction)
        if price.denominator == 1:
            node[:] = [
                "fix",
                list(direction),
                int(price),
                ["pending"],
                ["pending"],
                ["pending"],
            ]
        else:
            node[:] = ["cut", list(direction), floor(price), ["pending"], ["pending"]]

    def run(self, steps=-1, save=None, every=20):
        need(
            type(steps) is type(every) is int and steps >= -1 and every >= 1,
            "bad step limit or interval",
        )
        count = 0
        while not self.finished:
            budget = steps < 0 or count < steps
            if not budget and count == 0:
                break  # An imported document keeps its original bound.
            if budget and not self.planes:
                self.sample(tuple(self.doc["chosen"]))
            entry = next(self.pending(), None)
            if entry is None:
                # Imported line bounds can be valid yet too weak. Check the
                # whole frontier once it empties, even if it was mixed on entry.
                if (
                    self.imported
                    and not self.reopened
                    and not verify(self.m.problem, self.doc)["complete"]
                ):
                    if not budget:
                        break
                    self.reopened = True
                    self.doc["tree"] = ["pending"]
                    continue
                trim(self.doc)
                self.finished = True
                break
            if not budget:
                break
            self.step(entry)
            count += 1
            if save and count % every == 0:
                save(self.doc)
        if save:
            save(self.doc)
        return self.doc


class Journal:
    """Validate checkpoints before first publication or replacement on resume."""

    def __init__(self, path, problem, resume, source=None):
        self.path = Path(path)
        self.problem = problem
        self.previous = None
        self.source = Path(source) if source is not None else None
        need(not self.path.is_symlink(), "destination is a symbolic link")
        if self.path.exists():
            need(resume, "output exists, use --resume to extend a verified search")
            need(self.path.is_file(), "destination must be a regular file")
            need(
                self.source is None or not self.source.samefile(self.path),
                "input and proof must differ",
            )
            self.previous = self.path.read_bytes()
        self.unchanged()

    def unchanged(self):
        if self.source is not None:
            need(dump(read(self.source)) == dump(self.problem), "input changed during search")
        need(not self.path.is_symlink(), "destination is a symbolic link")
        if self.previous is None:
            need(not self.path.exists(), "destination already exists")
        else:
            need(
                self.path.is_file() and self.path.read_bytes() == self.previous,
                "destination changed during search",
            )

    def save(self, doc):
        data = encoded(doc)
        self.unchanged()
        if self.previous == data:
            return
        tmp = None
        try:
            with NamedTemporaryFile(dir=self.path.parent, delete=False) as f:
                tmp = Path(f.name)
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            encoded(verify(self.problem, read(tmp)))
            need(tmp.read_bytes() == data, "temporary output changed")
            self.unchanged()
            if self.previous is None:
                os.link(tmp, self.path)
            else:
                os.replace(tmp, self.path)
            self.previous = data
            self.unchanged()
        finally:
            if tmp is not None:
                tmp.unlink(missing_ok=True)


def main():
    cli_limits()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("proof")
    parser.add_argument("--bits", type=int, default=48)
    parser.add_argument(
        "--steps", type=int, default=500, help="limit node steps (-1 for no limit)"
    )
    parser.add_argument("--json", action="store_true", help="only the JSON report")
    parser.add_argument("--every", type=int, default=20)
    parser.add_argument(
        "--interval", action="store_true", help="use the guaranteed precision search"
    )
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.steps < -1 or args.every < 1:
        parser.error("--steps must be at least -1 and --every must be positive")
    problem = read(args.input)
    journal = Journal(args.proof, problem, args.resume, source=args.input)
    state = None if journal.previous is None else decode(journal.previous)
    need(journal.previous is None or state is not None, "missing state")
    search = Search(problem, args.bits, state, args.interval)
    if state is None or not (args.steps == 0 or search.finished):
        search.run(args.steps, journal.save, args.every)
    result = verify(problem, decode(journal.previous))
    journal.unchanged()
    present(result, args.json)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as e:
        raise SystemExit(str(e)) from e
