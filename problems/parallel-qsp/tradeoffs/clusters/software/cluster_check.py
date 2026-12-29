"""Check log norm certificates for degree-balanced splits at real rational sites.

No optimizer or numerical library is used. Coefficients are implicit. A row is
a tuple of multiplicities, always in the original order of the input sites.
"""

import json
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, gcd, lcm, prod
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dump(data):
    return json.dumps(data, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n"


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate JSON key")
        return obj

    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


# An absent option and the JSON value null are different inputs.
OMITTED = object()
TARGET_BITS = 70


class Input:
    """Scaled sites have an integral spacing of at least 2**shift."""

    def __init__(self, problem):
        require(type(problem) is dict and set(problem) == {"k", "q", "sites"}, "problem keys")
        k, q = self.k, self.q = problem["k"], problem["q"]
        require(type(k) is int and type(q) is int and k >= 2 and q >= 1, "need k>=2, q>=1")
        sites = problem["sites"]
        require(type(sites) is list and sites, "missing sites")
        x, counts = [], []
        for item in sites:
            require(type(item) is list and len(item) == 2, "site must be [root, count]")
            z, count = item
            require(type(z) in (str, int), "use integers or quoted rational numbers")
            require(type(count) is int and count > 0, "positive site counts required")
            x.append(Fraction(z))
            counts.append(count)
        self.n = k * q
        require(len(set(x)) == len(x), "merge repeated sites before solving")
        require(sum(counts) == self.n, "wrong total degree")
        self.z, self.full = tuple(x), tuple(counts)
        self.r = len(x)
        self.common = sorted(range(self.r), key=lambda i: (-counts[i], i))[:2]
        self.rare = [i for i in range(self.r) if i not in self.common]
        self.shift = 10 + TARGET_BITS + 4 * self.n.bit_length()
        self.scale = lcm(*(a.denominator for a in x)) << self.shift
        self.points = tuple(a.numerator * (self.scale // a.denominator) for a in x)
        height = max(self.scale, *map(abs, self.points)).bit_length()
        self.precision = (
            25 + 2 * TARGET_BITS + 4 * self.n.bit_length() + 2 * height.bit_length()
        )

    def budget(self):
        require(self.k <= 16, "search uses at most 16 slots")
        total = 1
        for i in self.rare:
            total *= comb(self.full[i] + self.k - 1, self.k - 1)
            require(total <= 100000, "too many tables for search, omit --search")

    def valid_row(self, row, whole=False):
        require(type(row) is list and len(row) == self.r, "row length")
        require(all(type(a) is int and 0 <= a <= b for a, b in zip(row, self.full)), "count")
        if not whole or tuple(row) != self.full:
            require(sum(row) == self.q, "slot degree")
        return tuple(row)

    def partition(self, rows):
        require(type(rows) is list and len(rows) == self.k, "slot count")
        result = tuple(self.valid_row(row) for row in rows)
        require(tuple(map(sum, zip(*result))) == self.full, "failure of the product identity")
        return result

    def comparisons(self, plans):
        require(type(plans) is dict, "comparison plans must be a JSON object")
        result = {}
        for name, rows in plans.items():
            require(
                type(name) is str
                and name.strip()
                and not name.startswith("#")
                and name not in {"cyclic", "rebalanced"},
                "invalid comparison name",
            )
            result[name] = self.partition(rows)
        return result


def ceildiv(u, v):
    return -(-u // v)


class Logs:
    """All interval endpoints are integers in units of 2**(-precision)."""

    def __init__(self, precision):
        self.p = precision
        self.unit = 1 << precision
        self.ln2 = self.series(1, 3)

    def series(self, a, b):
        """Enclose 2 atanh(a/b) for 0 <= a/b <= 1/3."""
        require(0 <= 3 * a <= b and b > 0, "bad series argument")
        if not a:
            return 0, 0
        s = self.unit
        lo, hi = s * a // b, ceildiv(s * a, b)
        l2, h2 = s * a**2 // b**2, ceildiv(s * a**2, b**2)
        lower, upper = 0, 0
        for j in range(ceildiv(self.p, 3)):
            lower += (2 * lo) // (2 * j + 1)
            upper += ceildiv(2 * hi, 2 * j + 1)
            lo, hi = (lo * l2) >> self.p, ceildiv(hi * h2, s)
        # The tail after t terms is at most 3/(4*9**t) < 1/s.
        return lower, upper + 1

    def ratio(self, a, b):
        """Natural log of a positive rational number, without a float conversion."""
        require(a > 0 and b > 0, "nonpositive logarithm")
        e = a.bit_length() - b.bit_length()
        a <<= max(-e, 0)
        b <<= max(e, 0)
        if a < b:
            a *= 2
            e -= 1
        lo, hi = self.series(a - b, a + b)
        y, z = self.ln2
        return lo + min(e * y, e * z), hi + max(e * y, e * z)

    def report(self, values):
        return [fixed(values[0], self.unit), fixed(values[1], self.unit, True)]


def fixed(u, v, upper=False):
    """A decimal enclosure endpoint rounded out at fifteen places."""
    w = ceildiv(u * 10**15, v) if upper else (u * 10**15) // v
    a, b = divmod(abs(w), 10**15)
    return ("-" if w < 0 else "") + f"{a}.{b:015}"


def unit_product(powers):
    """Is the product of positive integer bases with signed powers one?

    Split two bases across the fraction at a common divisor. Each split
    reduces the product of the distinct active bases by at least a factor
    of two. This does not construct that product or expand the powers.
    """
    terms = {}
    for base, exponent in powers.items():
        require(type(base) is int and base > 0 and type(exponent) is int, "rational product")
        if base > 1 and exponent:
            terms[base] = exponent
    while terms:
        a = next((x for x, n in terms.items() if n > 0), None)
        if a is None:
            return False
        for b, e in terms.items():
            if e < 0:
                g = gcd(a, b)
                if g > 1:
                    break
        else:
            # This numerator base is coprime to the whole denominator.
            return False
        u, v = terms.pop(a), terms.pop(b)
        for x, n in ((a // g, u), (b // g, v), (g, u + v)):
            if x > 1 and n:
                total = terms.get(x, 0) + n
                if total:
                    terms[x] = total
                else:
                    del terms[x]
    return True


def same_product(left, right):
    terms = Counter(left)
    terms.subtract(right)
    return unit_product(terms)


def peak(data, logs, row, proof):
    """Every occupied root in the interval cuts a gap.

    A bracket holds a maximizing point if its endpoints have the correct
    derivative signs or coincide with the corresponding ends of the gap.
    """
    occupied = [(z, a) for z, a in zip(data.points, row) if a]
    s = data.scale
    cuts = sorted({-s, s} | {z for z, _ in occupied if abs(z) < s})
    require(type(proof) is list and len(proof) + 1 == len(cuts), "missing gap")

    def slope(t, scale=1):
        # Sign at t/scale via a positive common denominator.
        return sum(
            (1 if t > scale * z else -1)
            * a
            * prod(abs(t - scale * b) for b, _ in occupied if b != z)
            for z, a in occupied
        )

    degree = sum(row)
    stride = 1 << data.shift

    def rational_maximum(a, b, lo, hi):
        """Return an exact gap maximizer if rational, else None.

        With D = s/stride, the log derivative numerator in the coordinate
        D*x is integral with leading coefficient degree. A rational root
        therefore has degree*D*x integral. Its candidate is unique because
        (hi-lo)*degree < stride. Check it exactly before using it.
        """
        if lo == hi or (lo == a and slope(lo) <= 0):
            return lo, 1
        if hi == b and slope(hi) >= 0:
            return hi, 1
        t = stride * ceildiv(lo * degree, stride)
        if t <= hi * degree and slope(t, degree) == 0:
            return t, degree
        return None

    bounds, exact = [], []
    for x, y, pair in zip(cuts[:-1], cuts[1:], proof, strict=True):
        require(type(pair) is list and len(pair) == 2, "bracket shape")
        l, r = pair
        require(
            type(l) is int and type(r) is int and x <= l <= r <= y and r - l <= 1,
            "bracket size or position",
        )
        require(all(not l <= z <= r for z, _ in occupied), "bracket at a pole")
        require((l == x or slope(l) >= 0) and (r == y or slope(r) <= 0), "derivative sign")
        lower, upper = 0, 0
        for z, count in occupied:
            d = min(abs(z - l), abs(z - r))
            lo, hi = logs.ratio(d, s)
            # log(d+w) <= log(d) + w/d for w >= 0.
            lower += count * lo
            upper += count * (hi + ceildiv((r - l) * logs.unit, d))
        bounds.append((lower, upper))
        at = rational_maximum(x, y, l, r)
        if at is None:
            exact.append(None)
        else:
            num, den = at
            terms = Counter()
            for root, count in occupied:
                terms[abs(root * den - num)] += count
                terms[s * den] -= count
            exact.append(terms)
    representation = None
    for (lower, _), terms in zip(bounds, exact):
        if terms is not None and all(
            upper <= lower or (other is not None and same_product(terms, other))
            for (_, upper), other in zip(bounds, exact)
        ):
            representation = terms
            break
    return tuple(map(max, zip(*bounds))), representation


def tables(data):
    """Distribute each rare site by separators. Slots are labeled first."""
    data.budget()
    k = data.k

    def distributions(n):
        for bars in combinations(range(1, n + k), k - 1):
            yield tuple(b - a - 1 for a, b in zip((0,) + bars, bars + (n + k,)))

    if not data.rare:
        return Counter({((),) * k: 1})
    result = Counter()
    for columns in product(*(distributions(data.full[i]) for i in data.rare)):
        rows = tuple(sorted(zip(*columns)))
        if all(sum(row) <= data.q for row in rows):
            result[rows] += 1
    return result


def cycles(data):
    offset = 0
    cols = []
    for count in data.full:
        cols.append(
            [(count + data.k - 1 - ((j - offset) % data.k)) // data.k for j in range(data.k)]
        )
        offset += count
    return tuple(zip(*cols))


def assess(problem, witness, search_required=False, plans=OMITTED):
    """Reconstruct every claimed interval from the supplied witnesses."""
    data = Input(problem)
    expected = None if plans is OMITTED else data.comparisons(plans)
    require(
        type(witness) is dict and set(witness) == {"peaks", "plans", "search"}, "proof fields"
    )
    logs = Logs(data.precision)
    nlo, nhi = logs.ratio(data.n, 1)
    require(nlo > 0, "log degree")
    intervals, factors = {}, {}
    used = set()
    require(type(witness["peaks"]) is list, "missing peaks")
    for item in witness["peaks"]:
        require(type(item) is list and len(item) == 2, "peak entry")
        row = data.valid_row(item[0], True)
        require(row not in intervals, "repeated row")
        intervals[row], factors[row] = peak(data, logs, row, item[1])

    def norm(row):
        require(row in intervals, "missing root-count witness")
        used.add(row)
        return intervals[row]

    @cache
    def signature(row):
        # Exact identities: a positive power and reflection of the interval.
        g = gcd(*row)
        sites = sorted((x, m // g) for x, m in zip(data.z, row) if m)
        flipped = [(-x, m) for x, m in reversed(sites)]
        return tuple(min(sites, flipped)), g

    def difference(plus, minus):
        """Interval for the log ratio, with exact cancellation when possible."""
        lo, hi = 0, 0
        forms, unknown, products = Counter(), Counter(), Counter()
        for rows, sign in ((plus, 1), (minus, -1)):
            for row in rows:
                x, y = norm(row)
                lo += x if sign > 0 else -y
                hi += y if sign > 0 else -x
                sig, g = signature(row)
                forms[sig] += sign * g
                if factors[row] is None:
                    unknown[sig] += sign * g
                else:
                    for d, count in factors[row].items():
                        products[d] += sign * count
        if not any(forms.values()) or (
            lo <= 0 <= hi and not any(unknown.values()) and unit_product(products)
        ):
            require(lo <= 0 <= hi, "exact identity outside log bounds")
            return 0, 0
        return lo, hi

    def cost(rows):
        lo, hi = difference(rows, (data.full,))
        require(hi >= 0, "product below full norm")
        return max(0, lo), hi

    def report(values):
        lo, hi = values
        return {
            "log_K": logs.report(values),
            "log_K_over_log_n": [fixed(lo, nhi), fixed(hi, nlo, True)],
        }

    def penalty(rows):
        """Every transfer away from these counts costs at least -loss."""
        if data.r == 1:
            return 0
        a, b = data.common
        loss = 0
        for j, x in enumerate(rows):
            for h, y in enumerate(rows):
                if j == h or not x[b] or not y[a]:
                    continue
                u, v = list(x), list(y)
                u[a] += 1
                u[b] -= 1
                v[a] -= 1
                v[b] += 1
                loss = max(loss, difference((x, y), (tuple(u), tuple(v)))[1])
        return min(data.full[a], data.full[b]) * loss

    def key(rows):
        return tuple(sorted(tuple(row[i] for i in data.rare) for row in rows))

    listed = witness["plans"]
    builtins = ("cyclic", "rebalanced")
    require(type(listed) is dict and set(builtins) <= set(listed), "plan names")
    records = data.comparisons(
        {name: rows for name, rows in listed.items() if name not in builtins}
    )
    if expected is not None:
        require(records == expected, "changed comparison plan")
    records.update((name, data.partition(listed[name])) for name in builtins)
    require(records["cyclic"] == cycles(data), "not the cyclic plan")
    require(key(records["rebalanced"]) == key(records["cyclic"]), "different rare counts")
    results = {name: report(cost(rows)) for name, rows in records.items()}
    summary = {
        "plans": results,
        "log_norm": logs.report(norm(data.full)),
        "peaks": len(intervals),
    }

    search = witness["search"]
    runs = []
    if search is not None:
        require(type(search) is list, "search data")
        target = tables(data)
        seen = set()
        for i, body in enumerate(search):
            rows = data.partition(body)
            label = key(rows)
            require(label in target and label not in seen, "unexpected or duplicate table")
            seen.add(label)
            records[f"#{i}"] = rows
            runs.append((rows, penalty(rows)))
        require(seen == set(target), "incomplete search")
    else:
        require(not search_required, "search required")

    winner = min(records, key=lambda name: (cost(records[name])[1], name))
    rows = records[winner]
    best = cost(rows)
    summary["chosen"] = {
        "name": winner,
        "rows": [list(row) for row in rows],
        "slot_log_norms": [logs.report(norm(row)) for row in rows],
        **report(best),
    }
    if runs:
        lower = max(0, min(cost(t)[0] - loss for t, loss in runs))
        require(lower <= best[1], "inconsistent bounds")
        exact = best[1] == 0 or all(difference(t, rows)[0] >= loss for t, loss in runs)
        limits = best if exact else (lower, best[1])
        require(
            limits[1] - limits[0] <= logs.unit >> TARGET_BITS, "minimum enclosure too wide"
        )
        summary["minimum"] = {
            "dyadic": {"numerators": list(limits), "denominator_power": data.precision},
            "exact_choice": exact,
            "rare_tables": len(target),
            "labeled_rare_tables": sum(target.values()),
            "proven_within_table": sum(loss == 0 for _, loss in runs),
            **report(limits),
        }
    require(used == set(intervals), "unused peak data")
    return summary


def verify(problem, record, search_required=False, plans=OMITTED):
    require(
        type(record) is dict and set(record) == {"problem", "witness", "report"},
        "certificate",
    )
    require(dump(record["problem"]) == dump(problem), "changed input")
    result = assess(problem, record["witness"], search_required, plans)
    require(dump(record["report"]) == dump(result), "wrong reported result")
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument(
        "--plans", type=Path, help="also match a specified list of comparisons"
    )
    parser.add_argument("--require-search", action="store_true")
    parser.add_argument(
        "--require-exact", action="store_true", help="require a proven optimal choice"
    )
    args = parser.parse_args()
    try:
        result = verify(
            load(args.input),
            load(args.certificate),
            args.require_search or args.require_exact,
            load(args.plans) if args.plans is not None else OMITTED,
        )
        if args.require_exact:
            require(result["minimum"]["exact_choice"], "choice not proved optimal")
    except (ValueError, OSError, ZeroDivisionError) as err:
        parser.error(str(err))
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
