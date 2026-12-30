"""Verify a count allocation with a degree cap using exact integer cuts.

All logs refer to amplitudes. This module has no optimization dependency.
Cost cuts are read at rational points and upper bounds on candidates
are recomputed by the continuous norm oracle.
"""

import json
import os
import re
import sys
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import cached_property
from math import gcd
from pathlib import Path

from peak import Peak


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pairs(items):
    answer = dict(items)
    need(len(answer) == len(items), "repeated key")
    return answer


def reject_float(value):
    raise ValueError("use integers or quoted fractions")


def read(file):
    return decode(Path(file).read_bytes())


def decode(data):
    return json.loads(
        data.decode("utf-8"),
        object_pairs_hook=pairs,
        parse_float=reject_float,
        parse_constant=reject_float,
    )


def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"


def vector(obj, r):
    need(
        type(obj) is list and len(obj) == r and all(type(i) is int for i in obj),
        "integer vector",
    )
    return tuple(obj)


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def minus(a):
    return tuple(-v for v in a)


def unit(r, i):
    return tuple(int(j == i) for j in range(r))


def point(pair):
    n, d = vector(pair, 2)
    need(
        d > 0 and abs(n) <= d and gcd(n, d) == 1, "a reduced point in the interval is required"
    )
    return Q(n, d)


def reduced_basis(order):
    """Pivot by the first available coordinate. Used only on equality paths."""
    basis = {}
    for a in order:
        row = list(a)
        for j in range(len(row)):
            if row[j] == 0:
                continue
            if j not in basis:
                basis[j] = row
                break
            prev = basis[j]
            row = [x * prev[j] - y * row[j] for x, y in zip(row, prev, strict=True)]
            scale = gcd(*row)
            if scale > 1:
                row = [x // scale for x in row]
    return basis


def coordinate(value):
    """Allow integer or quoted integer, fraction or ordinary decimal coordinates."""
    if type(value) is int:
        return Q(value)
    need(
        type(value) is str
        and value.isascii()
        and value
        and len(value) <= 16384
        and (
            match := re.fullmatch(
                r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:[.][0-9]*)?|[.][0-9]+)(?:[eE]([+-]?[0-9]{1,4}))?)",
                value,
            )
        )
        and abs(int(match.group(1) or 0)) <= 4096,
        "use quoted ordinary decimals or fractions",
    )
    try:
        return Q(value)
    except ZeroDivisionError as err:
        raise ValueError("zero coordinate denominator") from err


def cli_limits():
    # Keep a finite bound when allowing long decimal integers, including
    # dyadic probe denominators. An explicit interpreter limit takes priority.
    if "int_max_str_digits" not in sys._xoptions and "PYTHONINTMAXSTRDIGITS" not in os.environ:
        sys.set_int_max_str_digits(16384)


def encoded(obj):
    """Reject data which this interpreter would refuse to read back."""
    try:
        data = dump(obj).encode("utf-8")
        need(decode(data) == obj, "round trip failed")
        return data
    except (ValueError, RecursionError) as e:
        if isinstance(e, RecursionError):
            raise ValueError("certificate too deeply nested for the JSON runtime") from e
        raise ValueError(
            "Output cannot be encoded and reread at this integer limit. "
            "For trusted large data try python3 -X int_max_str_digits=32768."
        ) from e


def add_ratio(terms, x, t):
    need(x > 0, "need a positive ratio")
    terms[x.numerator] += t
    terms[x.denominator] -= t


def equal_product(terms):
    """Test a product of integer powers for equality to one by gcd splits."""
    powers = {b: t for b, t in terms.items() if t and b > 1}
    while powers:
        a = next((v for v, t in powers.items() if t > 0), None)
        if a is None:
            return False
        for b, t in powers.items():
            if t < 0 and (g := gcd(a, b)) > 1:
                break
        else:
            return False
        i, j = powers.pop(a), powers.pop(b)
        for c, e in ((a // g, i), (b // g, j), (g, i + j)):
            if c > 1 and e:
                v = powers.get(c, 0) + e
                if v:
                    powers[c] = v
                else:
                    powers.pop(c, None)
    return True


class Model:
    """The last slot is the complement. The first k-1 rows share a flat vector."""

    def __init__(self, problem, bits):
        need(type(bits) is int and 8 <= bits <= 4096, "bits must be an integer from 8 to 4096")
        need(type(problem) is dict, "problem object")
        key = "quadratics" if "quadratics" in problem else "sites"
        need(set(problem) - {"degrees"} == {"k", "q", key}, "problem keys")
        k = problem["k"]
        need(type(k) is int and 2 <= k <= 256, "use 2 to 256 slots")
        q = problem["q"]
        need(type(q) is int and q >= 1, "degree cap")
        sites = problem[key]
        need(type(sites) is list and sites, "site list")
        z = []
        m = []
        for item in sites:
            need(
                type(item) is list and len(item) in (2, 3),
                "use [real, count] or [real, imaginary part or squared height, count]",
            )
            a, b, count = item if len(item) == 3 else (item[0], 0, item[1])
            need(all(type(x) in (int, str) for x in (a, b)), "coordinates")
            need(type(count) is int and count >= 1, "positive multiplicity")
            b = coordinate(b)
            need(key == "sites" or b >= 0, "squared height must be nonnegative")
            z.append((coordinate(a), abs(b)))
            m.append(count)
        need(len(set(z)) == len(z), "combine equal or conjugate sites first")
        n = sum(m)
        need(n <= k * q, "insufficient capacity")
        degrees = None
        if "degrees" in problem:
            degrees = vector(problem["degrees"], k)
            need(
                min(degrees) >= 0 and max(degrees) <= q and sum(degrees) == n,
                "infeasible prescribed degrees",
            )
        elif n == k * q:
            degrees = (q,) * k
        self.degrees = degrees
        self.symmetric = degrees is None or len(set(degrees)) == 1
        self.problem = problem
        self.k = k
        self.q = q
        self.m = tuple(m)
        self.z = tuple(z)
        self.heights = tuple((a, h if key == "quadratics" else h * h) for a, h in z)
        self.n = n
        self.s = len(m)
        self.r = self.s * (k - 1)
        self.order = tuple(sorted(range(self.s), key=lambda i: (-m[i], i)))
        self.bits = bits
        self.b = bits + 20 + n.bit_length() + max(0, min(k, n).bit_length() - 2)
        self.margin = 4 * min(k, n)
        self.extra = n.bit_length() + 6
        self.peak = Peak(self.z, bits=self.b, squared=key == "quadratics")
        self.full = self.peak.row(self.m)
        self.anchor = self.order[-1]
        self.reflection = None
        reflected = tuple((-a, b) for a, b in z)
        if set(reflected) == set(z):
            perm = tuple(z.index(w) for w in reflected)
            if self.m == tuple(m[i] for i in perm):
                self.reflection = perm

    @property
    def domain(self):
        return self._constraints[0]

    @property
    def fixed(self):
        return self._constraints[1]

    @cached_property
    def _constraints(self):
        """Materialize dense rows only when a proof or search needs them."""
        domain = []
        fixed = []
        k, s, r = self.k, self.s, self.r
        for i, count in enumerate(self.m):
            a = tuple(int(j % s == i) for j in range(r))
            domain.append((a, count))
        # The last row is nonnegative by the site bounds. Its sum is the residual.
        ones = (1,) * r
        for l in range(k - 1):
            a = tuple(int(j // s == l) for j in range(r))
            h = self.q if self.degrees is None else self.degrees[l]
            domain.append((a, h))
            if self.degrees is not None:
                domain.append((minus(a), -h))
                fixed.append((a, h))
        if self.degrees is None:
            domain.append((minus(ones), self.q - self.n))
        if self.symmetric:
            i = self.anchor
            rare = self.m[i]
            # Sort the rarest count increasingly by permuting the slots.
            for j in range(k - 1):
                a = unit(r, j * s + i)
                cap = rare // (k - j)
                domain.append((a, cap))
                if cap == 0:
                    fixed.append((a, 0))
                if k > 2:
                    if j == k - 2:
                        row = tuple(int(c % s == i) + a[c] for c in range(r))
                        domain.append((row, rare))
                    else:
                        row = tuple(v - int(c == (j + 1) * s + i) for c, v in enumerate(a))
                        domain.append((row, 0))

        return domain, fixed

    def rows(self, x):
        head = tuple(tuple(x[j : j + self.s]) for j in range(0, self.r, self.s))
        return head + (
            tuple(self.m[i] - sum(col) for i, col in enumerate(zip(*head, strict=True))),
        )

    def row(self, values):
        """Check the original capacity, inventory and symmetry conditions."""
        x = vector(values, self.r)
        rows = self.rows(x)
        totals = tuple(map(sum, rows))
        need(
            all(min(u) >= 0 for u in rows)
            and max(totals) <= self.q
            and (self.degrees is None or self.degrees == totals),
            "infeasible count allocation",
        )
        if self.symmetric:
            rare = [u[self.anchor] for u in rows]
            need(rare == sorted(rare), "infeasible count allocation")
        return x

    def equivalents(self, x):
        """All permutations tie, even if a permutation leaves the feasible set."""
        rows = self.rows(x)
        eq = {tuple(sorted(rows))}
        if self.reflection:
            eq.add(tuple(sorted(tuple(row[j] for j in self.reflection) for row in rows)))
        return eq

    def tied(self, x, y):
        """Prove equality by powers, rowwise reflections and rational endpoints."""
        if tuple(sorted(self.rows(y))) in self.equivalents(x):
            return True
        shapes = Counter()
        exemplar = {}
        for u, sign in ((x, 1), (y, -1)):
            for row in self.rows(u):
                d = gcd(*row)
                if not d:
                    continue
                p = tuple(t // d for t in row)
                shape = min(
                    tuple(
                        sorted(
                            (a * e, h, t)
                            for t, (a, h) in zip(p, self.heights, strict=True)
                            if t
                        )
                    )
                    for e in (-1, 1)
                )
                shapes[shape] += d * sign
                exemplar[shape] = p

        powers = Counter()
        for shape, count in shapes.items():
            if count:
                p = exemplar[shape]
                end = self.peak.endpoint(p)
                if end is None:
                    return False
                for t, (a, h) in zip(p, self.heights, strict=True):
                    if t:
                        add_ratio(powers, (end - a) ** 2 + h, count * t)
        return equal_product(powers)

    def value(self, x):
        low = high = 0
        pts = []
        for row in self.rows(x):
            lo, hi, a = self.peak.row(row)
            low += lo
            high += hi
            pts.append(a)
        return low, high, *pts

    def plane(self, *pts):
        need(len(pts) == self.k, "expected a probe per slot")
        values = [self.peak.values(x, self.b + self.extra) for x in pts]
        w = values[-1]
        return tuple(l - h for v in values[:-1] for l, h in zip(v, w, strict=True)), dot(
            self.m, w
        )


def span(m, x, step):
    """Largest nonnegative j with x+j*step in the count and cap box."""
    limit = [a // (-b) for a, b in zip(x, step, strict=True) if b < 0]
    for a, b in m.domain:
        v = dot(a, step)
        if v > 0:
            limit.append((b - dot(a, x)) // v)
    return min(limit)


def secant(m, x, v):
    """Lower support on the whole integer line by the two adjacent values."""
    lo, hi, *_ = m.value(x)
    bound = lo
    optimal = True
    for step in (v, minus(v)):
        d = span(m, x, step)
        if d:
            near = tuple(a + b for a, b in zip(x, step, strict=True))
            nxt = m.value(near)[0]
            if nxt < hi and not m.tied(x, near):
                optimal = False
                bound = min(bound, nxt + (d - 1) * (nxt - hi))
    return bound, optimal


def line(node, m, eq):
    need(len(node) == 3, "line dimensions")
    u = m.row(node[1])
    v = vector(node[2], m.r)
    need(gcd(*v) == 1, "line direction must be primitive")
    need(len(reduced_basis(a for a, _ in eq)) == m.r - 1, "a line must have dimension one")
    for a, b in eq:
        need(dot(a, u) == b and dot(a, v) == 0, "line does not satisfy equalities")
    return u, secant(m, u, v)


def plain_unit(m, u):
    rows = tuple(row for row in m.rows(u) if any(row))
    if len(rows) <= 1 or m.s == 1:
        return True
    if all(all(a * m.n == b * sum(row) for a, b in zip(row, m.m, strict=True)) for row in rows):
        return True
    # If all factors peak at one endpoint by the sign of their real
    # parts, non-uniqueness at a vertical site is harmless.
    if any(all(e * a <= 0 for a, h in m.heights) for e in (-1, 1)):
        return True
    # A reflected pair has squared modulus t^2 + 2(h-a^2)t + (h+a^2)^2
    # at t=x^2. Convexity on [0,1] gives simultaneous endpoint maxima
    # when its value at one is at least its value at zero.
    index = {z: i for i, z in enumerate(m.heights)}
    for e in (-1, 1):
        adverse = [(i, a, h) for i, (a, h) in enumerate(m.heights) if e * a > 0]
        if all(
            1 + 2 * (h - a * a) >= 0
            and (j := index.get((-a, h))) is not None
            and all(row[i] <= row[j] for row in rows)
            for i, a, h in adverse
        ):
            return True
    a = m.peak.endpoint(rows[0])
    return a is not None and all(a == m.peak.endpoint(row) for row in rows[1:])


def branches(node, r):
    kind = node[0]
    need(
        (kind == "fix" and len(node) == 6) or (kind == "cut" and len(node) == 5),
        "invalid split",
    )
    a = vector(node[1], r)
    t = node[2]
    need(any(a) and type(t) is int, "direction or level")
    if kind == "fix":
        yield 4, [(a, t), (minus(a), -t)], [(a, t)]
        yield 3, [(a, t - 1)], []
    else:
        yield 3, [(a, t)], []
    yield len(node) - 1, [(minus(a), -t - 1)], []


def contradiction(node, rows, prices, r, allowance):
    """Check the nonnegative linear combination forcing 0 < 0."""
    need(len(node) == 2 and type(node[1]) is list, "bad multipliers")
    w = [0] * r
    mass = total = 0
    for pair in node[1]:
        i, c = vector(pair, 2)
        need(-len(prices) <= i < len(rows) and c > 0, "invalid inequality index or weight")
        a, b = rows[i] if i >= 0 else prices[-1 - i]
        if i < 0:
            mass += c
        total += c * b
        for j, v in enumerate(a):
            w[j] += c * v
    need(min(w) >= 0, "negative combined coefficient")
    if total < 0:
        return True
    need(total < allowance * mass, "no contradiction")
    return False


KEYS = {"interval", "schema", "input", "bits", "chosen", "cuts", "tree"}
SCHEMA = "price-cuts-4"


def verify(problem, proof, complete=False, exact=False, bits=None):
    need(
        type(proof) is dict and set(proof) == KEYS and proof["schema"] == SCHEMA,
        "certificate keys",
    )
    need(dump(problem) == dump(proof["input"]), "different input")
    need(type(proof["interval"]) is bool, "interval setting")
    if bits is not None:
        need(
            type(bits) is int
            and 8 <= bits <= 4096
            and type(proof["bits"]) is int
            and proof["bits"] >= bits,
            "proof precision below the requested minimum",
        )
    m = Model(problem, proof["bits"])
    margin = m.margin if proof["interval"] else 0
    best = m.row(proof["chosen"])
    lo, hi, *_ = m.value(best)
    prices = []
    need(type(proof["cuts"]) is list, "missing probe pairs")
    for pair in proof["cuts"]:
        need(type(pair) is list and len(pair) == m.k, "invalid probe tuple")
        a, c = m.plane(*map(point, pair))
        prices.append((a, (hi << m.extra) - 1 - c))

    root = proof["tree"]
    simple = type(root) is list and root and root[0] in ("pending", "unit")
    stack = [(root, [], [])] if simple else [(root, m.domain, m.fixed)]
    counts = {"line": 0, "pending": 0, "one": 0, "no": 0, "fix": 0, "cut": 0, "unit": 0}
    lower = lo
    proved = True
    while stack:
        node, rows, eq = stack.pop()
        need(
            type(node) is list and node and type(node[0]) is str and node[0] in counts,
            "invalid node",
        )
        kind = node[0]
        counts[kind] += 1
        if kind == "pending":
            need(
                len(node) == 1
                or (len(node) == 2 and type(node[1]) is int and 1 <= node[1] <= 8),
                "pending node",
            )
            proved = False
        elif kind == "unit":
            need(
                len(node) == 1 and (plain_unit(m, best)),
                "unit witness",
            )
        elif kind == "no":
            if not contradiction(node, rows, prices, m.r, margin << m.extra):
                lower = min(lower, hi - margin)
                proved = False
        elif kind == "line":
            u, (score, local) = line(node, m, eq)
            lower = min(lower, score)
            proved = proved and (score >= hi or (local and m.tied(u, best)))
        elif kind == "one":
            need(len(node) == 2, "single point node")
            u = m.row(node[1])
            need(all(dot(a, u) == b for a, b in eq), "point misses equality")
            need(len(reduced_basis(a for a, _ in eq)) == m.r, "point not isolated")
            if not m.tied(u, best):
                v = m.value(u)[0]
                lower = min(lower, v)
                proved = proved and v >= hi
        else:
            for j, ineq, new in branches(node, m.r):
                stack.append((node[j], rows + ineq, eq + new))

    is_unit = plain_unit(m, best)
    low = max(0, lower - m.full[1]) if not counts["pending"] else 0
    high = hi - m.full[0]
    chosen = [max(0, lo - m.full[1]), high]
    if is_unit:
        chosen = [0, 0]
        high = low = 0
        proved = True
    finished = not counts["pending"] and 0 <= high - low <= 1 << (m.b - m.bits)
    need(not complete or finished, "tree incomplete or minimum interval too wide")
    need(not exact or (proved and finished), "exact choice is not established")
    return {
        "rows": [list(row) for row in m.rows(best)],
        "log_norms": {
            "denominator_power": m.b,
            "factors": [list(m.peak.row(row)[:2]) for row in m.rows(best)],
            "product": list(m.full[:2]),
        },
        "bits": m.bits,
        "interval": proof["interval"],
        "degrees": [sum(row) for row in m.rows(best)],
        "log_K": {"denominator_power": m.b, "chosen": chosen, "minimum": [low, high]},
        "complete": finished,
        "exact_choice": proved and finished,
        "nodes": counts,
        "probe_tuples": len(prices),
    }


def decimal(n, exponent, up=False):
    """Convert a nonnegative dyadic endpoint, rounded out to 15 decimals."""
    digits = 15
    u = 10**digits
    x = (n * u + (1 << exponent) - 1 if up else n * u) >> exponent
    return f"{x // u}.{x % u:015d}"


def present(report, json_only=False):
    data = encoded(report).decode("utf-8")
    if not json_only:
        obj = report["log_K"]
        b = obj["denominator_power"]
        info = []
        for name in ("chosen", "minimum"):
            l, h = obj[name]
            info.append(f"{name} log K in [{decimal(l, b)}, {decimal(h, b, True)}]")
        info.append(
            "Exact minimizing allocation proved."
            if report["exact_choice"]
            else "Minimum enclosed. Optimality of the chosen rows unresolved."
            if report["complete"]
            else "Partial certificate. No optimality claim."
        )
        print(*info, sep="\n")
    print(data, end="")


def main():
    cli_limits()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("proof")
    parser.add_argument("--bits", type=int, help="reject proof precisions below this value")
    parser.add_argument(
        "--complete", action="store_true", help="require the certified log tolerance"
    )
    parser.add_argument(
        "--exact", action="store_true", help="require a proved minimizing choice"
    )
    parser.add_argument("--json", action="store_true", help="only the JSON report")
    args = parser.parse_args()
    present(
        verify(read(args.input), read(args.proof), args.complete, args.exact, args.bits),
        args.json,
    )


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as e:
        raise SystemExit(str(e)) from e
