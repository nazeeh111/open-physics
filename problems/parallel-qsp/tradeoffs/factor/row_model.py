"""Compressed slots, continuous costs and the independent row-price reader.

A row lists site multiplicities in input order. A plan maps distinct rows
to positive integer repetition counts. Nothing here iterates over k slots.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, gcd

from check import insist, nat
from peak import Peak


def dot(row, weights):
    return sum(x * y for x, y in zip(row, weights, strict=True))


def vectors_independent(columns):
    """Integer elimination. The number of vectors equals the support size."""
    basis = {}
    for col in columns:
        x = list(col)
        for j in range(len(x)):
            if x[j] == 0:
                continue
            if j not in basis:
                basis[j] = x
                break
            prev = basis[j]
            x = [v * prev[j] - x[j] * p for v, p in zip(x, prev, strict=True)]
            g = gcd(*x)
            if g > 1:
                x = [v // g for v in x]
        else:
            return False
    return True


def box(k, q, m, radius):
    """Necessary per-slot bounds, also accounting for all other slots."""
    bounds = []
    for n in m:
        a = Q(n, k)
        l = max(0, ceil(a - radius), n - (k - 1) * q)
        h = min(q, n, floor(a + radius))
        insist(l <= a <= h, "no allocation satisfies the radius")
        bounds.append((l, h))
    return bounds


def inventory(data, pool):
    k, q = data["k"], data["q"]
    m = tuple(pool.values())
    r = Q(data.get("radius", q))
    return k, q, m, box(k, q, m, r)


def enumerate_rows(k, q, m, bounds):
    """Visit exactly the allowed rows, with their sums between n-(k-1)q and q."""
    total = sum(m)
    partial = [0] * len(m)
    suffix_low = sum(l for l, h in bounds)
    suffix_high = sum(h for l, h in bounds)

    def visit(i, used, left, right):
        if i == len(m):
            yield tuple(partial)
            return
        l, h = bounds[i]
        left -= l
        right -= h
        low = max(l, total - (k - 1) * q - used - right)
        high = min(h, q - used - left)
        for a in range(low, high + 1):
            partial[i] = a
            yield from visit(i + 1, used + a, left, right)

    yield from visit(0, 0, suffix_low, suffix_high)


def short_list(data, pool, limit):
    """Stop after the first row beyond the configured budget."""
    rows = []
    for row in enumerate_rows(*inventory(data, pool)):
        if len(rows) >= limit:
            return None
        rows.append(row)
    return rows


def parity(mask, row):
    """Binary linear functional on the column (1,row) modulo two."""
    return ((mask & 1) + sum(x for i, x in enumerate(row, 1) if mask >> i & 1)) % 2


def valid_cut(mask, k, m):
    return (
        type(mask) is int
        and 0 < mask < 1 << (len(m) + 1)
        and ((mask & 1) * k + sum(x for i, x in enumerate(m, 1) if mask >> i & 1)) % 2 == 1
    )


class Model:
    def __init__(self, data, pool, bits, limit=None):
        self.k, self.q, self.m, self.box = inventory(data, pool)
        self.s = len(pool)
        self.z = tuple(pool)
        self.b = bits + self.k.bit_length() + 4
        self.bits = bits
        self.peak = Peak(self.z, self.b, squared=True)
        self.rows = None if limit is None else short_list(data, pool, limit)
        insist(
            limit is None or self.rows is not None,
            "too many legal row types, raise --row-limit or try prices or cyclic",
        )
        self.norm = lru_cache(maxsize=None)(lambda u: self.peak.row(u)[:2])

    def check(self, raw):
        insist(type(raw) is list and raw, "missing rows")
        plan = {}
        for item in raw:
            insist(type(item) is list and len(item) == 2, "use [repetitions, row]")
            times, row = item
            nat(times, 1)
            insist(
                type(row) is list
                and len(row) == self.s
                and all(l <= nat(x) <= h for x, (l, h) in zip(row, self.box, strict=True))
                and sum(row) <= self.q,
                "inadmissible row",
            )
            insist(tuple(row) not in plan, "merge repeated rows")
            plan[tuple(row)] = times
        insist(
            sum(plan.values()) == self.k
            and tuple(sum(times * u[i] for u, times in plan.items()) for i in range(self.s))
            == self.m,
            "rows do not reconstruct the input",
        )
        return plan

    def unit(self, plan):
        """Proportional rows, or the same certified endpoint in every slot."""
        active = [u for u in plan if any(u)]
        n = sum(self.m)
        if all(
            all(v * n == w * sum(u) for v, w in zip(u, self.m, strict=True)) for u in active
        ):
            return True
        if all(a <= 0 for a, h in self.z) or all(a >= 0 for a, h in self.z):
            return True
        ends = {self.peak.endpoint(u) for u in active}
        return None not in ends and len(ends) == 1

    def forced(self, plan):
        # All rows are singletons or empty, or only one row is legal.
        return self.q == 1 or (self.rows is not None and len(self.rows) == 1)

    def exposure(self, plan, masks):
        """For an isolated incumbent, any different integer plan pays >= 1."""
        active = [a for a in masks if sum(t * parity(a, u) for u, t in plan.items()) == 1]
        tight = vectors_independent((1, *u, *(parity(a, u) for a in active)) for u in plan)
        if not tight:
            return None, 0
        penalty = {u: int(u not in plan) + sum(parity(a, u) for a in active) for u in self.rows}
        return penalty, len(active)

    def bound(self, plan, dual):
        """Check prices on every column, without invoking the optimization code."""
        insist(
            type(dual) is dict and set(dual) == {"prices", "cuts", "isolate", "denominator"},
            "invalid price proof",
        )
        p = dual["prices"]
        den = nat(dual["denominator"], 1)
        insist(
            type(p) is list and len(p) == self.s + 1 and all(type(x) is int for x in p),
            "invalid equality prices",
        )
        y = {}
        insist(type(dual["cuts"]) is list, "invalid cuts")
        for pair in dual["cuts"]:
            insist(type(pair) is list and len(pair) == 2, "invalid parity term")
            a, v = pair
            insist(valid_cut(a, self.k, self.m) and a not in y, "invalid parity cut")
            y[a] = nat(v)
        isolated = dual["isolate"]
        insist(type(isolated) is bool, "invalid isolation flag")
        offset = 0
        if isolated:
            penalty, offset = self.exposure(plan, y)
            insist(penalty is not None, "incumbent is not isolated")
        for u in self.rows:
            score = self.norm(u)[1]
            if isolated:
                score -= 2 * self.k * penalty[u]
            insist(
                dot((1, *u), p) + sum(v * parity(a, u) for a, v in y.items()) <= den * score,
                "price exceeds a legal row",
            )
        z = dot((self.k, *self.m), p) + sum(y.values())
        # Ceil before subtracting the approximation allowance. The sum of
        # rounded integer upper costs is itself integral in scaled log units.
        return -(-z // den) + 2 * self.k * (offset if isolated else -1)


def verify(data, pool, record, bits, limit=None):
    insist(
        type(record) is dict
        and set(record) == {"slots", "dual", "bits", "format"}
        and record["format"] == "row-prices-1",
        "unknown row proof",
    )
    insist(type(record["bits"]) is int and record["bits"] == bits, "wrong precision")
    m = Model(data, pool, bits, limit)
    plan = m.check(record["slots"])
    if limit is None:
        insist(plan == initial(m), "wrong cyclic table")
    l, h = m.norm(m.m)
    lower = sum(t * m.norm(u)[0] for u, t in plan.items())
    upper = sum(t * m.norm(u)[1] for u, t in plan.items())
    a, b = max(0, lower - h), upper - l
    key = "feasible"
    floor = 0
    dual = record["dual"]
    unit = m.unit(plan)
    if dual is not None:
        insist(limit is not None, "unexpected dual for a cyclic split")
        bound = m.bound(plan, dual)
        if bound >= upper:
            key = "support"
            floor = a
        else:
            key = "interval"
            floor = max(0, min(bound, lower) - h)
    else:
        insist(limit is None or unit or m.forced(plan), "missing price proof")
    if unit or b == 0:
        key = "unit"
        a = b = floor = 0
    elif m.forced(plan):
        key = "forced"
        floor = a
    exact = key not in ("feasible", "interval")
    insist(0 <= floor <= a <= b, "inconsistent row bounds")
    return dict(
        rows=[dict(times=t, counts=list(u), log_norm=list(m.norm(u))) for u, t in plan.items()],
        log_full=[l, h],
        log_K=dict(denominator_power=m.b, chosen=[a, b], minimum=[floor, b]),
        criterion=key,
        exact_choice=exact,
        complete=exact or (key == "interval" and b - floor <= 1 << (m.b - bits)),
        legal_rows=None if m.rows is None else len(m.rows),
        parity_tests=0 if dual is None else len(dual["cuts"]),
    )


def cyclic(totals, k, order):
    """Sweep the breakpoints of consecutive remainder intervals modulo k."""
    jumps = {}
    base = [t // k for t in totals]
    start = 0
    for i in order:
        r = totals[i] % k
        if r:
            end = (start + r) % k
            jumps.setdefault(start, []).append((i, 1))
            jumps.setdefault(end, []).append((i, -1))
            if end < start:
                base[i] += 1
            start = end
    plan = Counter()
    last = 0
    for j in sorted(jumps):
        if last < j:
            plan[tuple(base)] += j - last
        for i, d in jumps[j]:
            base[i] += d
        last = j
    plan[tuple(base)] += k - last
    return plan


def reference(m):
    """The cyclic comparison takes sites in increasing coordinate order."""
    return cyclic(m.m, m.k, sorted(range(m.s), key=m.z.__getitem__))


def initial(m):
    """Use one nonempty slot if allowed, otherwise apply the count sweep."""
    if sum(m.m) <= m.q and all(l == 0 and h == x for x, (l, h) in zip(m.m, m.box, strict=True)):
        return Counter({m.m: 1, (0,) * m.s: m.k - 1})
    return reference(m)


def pack(plan):
    return [[t, list(u)] for u, t in sorted(plan.items()) if t]
