"""Exact algebraic candidate cover for the best balanced one-quota bound."""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path

from exact import chain, enclose, isolate, rational, remainder, sign, variations
from geometry import (
    Arrangement,
    Graph,
    Site,
    along,
    arrangement,
    complement,
    parts,
    power_product,
    price,
    univariate,
)


def canonical(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False)


def read(path):
    def unique(items):
        result = dict(items)
        if len(result) != len(items):
            raise ValueError("duplicate key")
        return result

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def parse(doc):
    if (
        type(doc) is not dict
        or set(doc) != {"k", "types"}
        or type(doc["k"]) is not int
        or doc["k"] != 2
        or type(doc["types"]) is not list
    ):
        raise ValueError("expected k=2 and a list of types")
    result = []
    seen = set()
    for item in doc["types"]:
        if type(item) is not list or len(item) != 3:
            raise ValueError("each type is [real part, squared height, multiplicity]")
        x, h, m = item
        if type(x) not in (str, int) or type(h) not in (str, int):
            raise ValueError("write noninteger rationals as strings")
        x, h = F(x), F(h)
        if type(m) is not int or m < 1 or h < 0:
            raise ValueError("invalid multiplicity or squared height")
        if (x, h) in seen:
            raise ValueError("combine coincident sites")
        seen.add((x, h))
        result.append(Site(x, h, m))
    if sum(parts(result)) < 2:
        raise ValueError("degree must be at least two")
    return tuple(result)


def midpoint(box):
    return (box[0] + box[1]) / 2


def down(x, grid):
    return F((x * grid).__floor__(), grid)


def up(x, grid):
    return F((x * grid).__ceil__(), grid)


def sqrt_bounds(lo, hi, grid):
    def lower(x):
        return F(isqrt(int(x * grid * grid)), grid)

    l, r = lower(lo), lower(hi)
    return l, r if r * r == hi else r + F(1, grid)


def image(g, box):
    """Exact range on a monotone branch, clipped to the closed square."""
    l, h = box
    a, b = g.denominator
    if (a + b * l) * (a + b * h) <= 0:
        # The true pole was excluded before isolation. A broad interval
        # still containing one will shrink in subsequent passes.
        return F(-1), F(1)
    p, q = sorted((g.at(l), g.at(h)))
    return None if q < -1 or p > 1 else (max(F(-1), p), min(F(1), q))


def common(p, q):
    while q:
        p, q = q, remainder(p, q)
    return chain(p) if len(p) > 1 else ()


def diagonal(p, q, x, y, common_chain):
    """Can skip x=y if both isolators describe the same algebraic point."""
    a, b = x
    c, d = y
    if a == b and c == d:
        return a == c
    if a == b:
        return c < a <= d and sign(q, a) == 0
    if c == d:
        return a < c <= b and sign(p, c) == 0
    l, h = max(a, c), min(b, d)
    if l >= h:
        return False
    seq = common_chain(p, q)
    return bool(seq) and variations(seq, l) > variations(seq, h)


ENDS = ((F(-1), F(-1)), (F(1), F(1)))


class Plan:
    """Generate the finite cover once, allowing repeated exact refinements."""

    def __init__(self, sites, all_arcs=False):
        self.sites = sites
        self.counts = parts(sites)
        self.strip = not all_arcs and all(2 * z.a * z.a <= 1 for z in sites)
        if self.strip:
            # A common endpoint weight moves either probe orientation to
            # the corresponding corner without weakening any strict price.
            vertices = tuple((Graph((j, 0), (1, 0)), rational(-j)) for j in (-1, 1))
            self.arrangement = Arrangement((), (), vertices, 0, 0)
            self.polys = {self.counts: ()}
            self.arc_polys = {}
            self.common = None
            return
        self.arrangement = arrangement(sites, all_arcs)
        terms = {self.counts}
        for row in self.arrangement.rows:
            terms.add(row)
            terms.add(complement(self.counts, row))
        self.polys = {row: univariate(sites, row) for row in sorted(terms)}
        # Different expressions may induce the same critical equation.
        # Every candidate is priced by the original envelope, so a
        # representative row per equation on each graph suffices.
        self.arc_polys = {}
        for g, row in self.arrangement.arcs:
            p = along(sites, row, g)
            if p:
                self.arc_polys.setdefault((g, p), row)
        self.common = lru_cache(maxsize=512)(common)

    def candidates(self, bits, roots):
        for row in self.arrangement.rows:
            p = self.polys[row]
            q = self.polys[complement(self.counts, row)]
            for a in ENDS + roots(p):
                for b in ENDS + roots(q):
                    if not diagonal(p, q, a, b, self.common):
                        yield a, b, "separable", {"row": list(row)}
        for (g, p), row in self.arc_polys.items():
            for a in roots(p):
                b = image(g, a)
                if b is not None:
                    yield (
                        a,
                        b,
                        "switch",
                        {"row": list(row), "graph": list(map(list, g))},
                    )
        for g, key in self.arrangement.vertices:
            a = enclose(key, bits)
            b = image(g, a)
            if b is not None:
                yield (
                    a,
                    b,
                    "vertex",
                    {"graph": list(map(list, g)), "abscissa": list(key)},
                )

    def evaluate(self, bits):
        counts = self.counts

        @lru_cache(None)
        def roots(p):
            return isolate(p, bits) if p else ()

        @lru_cache(8192)
        def values(box):
            l, h = box
            mid = midpoint(box)
            return (
                tuple((mid - z.a) ** 2 + z.h for z in self.sites),
                tuple(max(abs(l - z.a), abs(h - z.a)) ** 2 + z.h for z in self.sites),
            )

        # Even an isolator midpoint can hit a nearby unrelated zero.
        # Of these distinct probes at least one avoids every real site.
        zeros = {z.a for z in self.sites if not z.h}
        peak = next(x for i in range(len(zeros) + 1) if (x := F(1, i + 1)) not in zeros)
        full_lo = full_hi = power_product(values((peak, peak))[0], counts)
        for a in ENDS + roots(self.polys[counts]):
            sample, upper = values(a)
            v = power_product(sample, counts)
            if v > full_lo:
                full_lo, peak = v, midpoint(a)
            full_hi = max(full_hi, power_product(upper, counts))
        # Keep the exact rational lower witness for normalization, so
        # equality with an attained endpoint can be certified. Print
        # the full band with compact outward rounding.
        places = max(
            0,
            bits
            + 4
            + full_lo.denominator.bit_length()
            - full_lo.numerator.bit_length(),
        )
        observed = full_lo
        full_lo = down(full_lo, 1 << places)
        full_hi = up(full_hi, 1 << places)
        if not full_lo:
            raise ArithmeticError("expected a positive full norm")
        best = bound = F(0)
        witness = None
        visited = Counter()
        live = []
        for a, b, kind, data in self.candidates(bits, roots):
            visited[kind] += 1
            x, xx = values(a)
            y, yy = values(b)
            hi = price(xx, yy, counts)[0]
            bound = max(bound, hi)
            if hi <= observed or hi < best:
                continue
            live.append((hi, a, b, kind, data))
            value, j, order = price(x, y, counts)
            if value > hi:
                raise ArithmeticError("nonmonotone box price")
            if value > best:
                best = value
                witness = midpoint(a), midpoint(b), j, order, kind
        lo = max(F(1), best / full_hi)
        hi = max(F(1), bound / observed)
        if hi < lo:
            raise ArithmeticError("invalid global enclosure")
        # Strict optima must survive this filter, including all ties.
        remaining = [(a, b, kind, data) for u, a, b, kind, data in live if u >= best]
        return lo, hi, peak, full_lo, full_hi, witness, visited, remaining


def solve(doc, bits=40, all_arcs=False):
    if type(all_arcs) is not bool:
        raise ValueError("arc flag must be boolean")
    if type(bits) is not int or bits < 1:
        raise ValueError("positive integer precision required")
    sites = parse(doc)
    plan = Plan(sites, all_arcs)
    arr = plan.arrangement
    work = bits + 12
    grid = 1 << (bits + 4)
    while True:
        lo, hi, peak, hl, hh, witness, visited, remaining = plan.evaluate(work)
        low, high = down(lo, grid), up(hi, grid)
        narrow = low <= 1 or all(
            (v - u) * (1 << bits) <= 1 for a, b, _, _ in remaining for u, v in (a, b)
        )
        if (high - low) * (1 << bits) <= 1 and narrow:
            break
        work *= 2
    report = {
        "format": "quota-algebra-1",
        "input_sha256": sha256(canonical(doc).encode()).hexdigest(),
        "bits": bits,
        "method": "strip" if plan.strip else "arrangement",
        "all_arcs": all_arcs,
        "work_bits": work,
        "degree": sum(plan.counts),
        "status": "strict" if low > 1 else "unit" if high == 1 else "enclosed",
        "lambda_squared": list(map(str, (low, high))),
        "lambda": list(map(str, sqrt_bounds(low, high, grid))),
        "full_squared_norm": list(map(str, (hl, hh))),
        "full_lower_at": str(peak),
        "witness": None,
        "contenders": [],
        "counts": {
            "switch_graphs": arr.switches,
            "face_samples": arr.samples,
            "rows": len(arr.rows),
            "arc_equations": len(plan.arc_polys),
            "candidate_boxes": dict(visited),
        },
    }
    if low > 1:
        if not remaining:
            raise ArithmeticError("no algebraic candidate covers a strict maximum")
        report["contenders"] = [
            {"x": list(map(str, a)), "y": list(map(str, b)), "kind": kind, **data}
            for a, b, kind, data in remaining
        ]
        x, y, j, order, kind = witness
        group = []
        remaining = 2 * j - 1
        for i in order:
            if remaining == 0:
                break
            group.append(i)
            remaining -= plan.counts[i]
        if remaining or x == y:
            raise ArithmeticError("a strict prefix cannot split a tie")
        report["witness"] = {
            "x": str(x),
            "y": str(y),
            "group": sorted(group),
            "quota": j - 1,
            "source": kind,
        }
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cli.add_argument(
        "--bits", type=int, help="absolute precision for Lambda squared (default 40)"
    )
    cli.add_argument(
        "--all-arcs",
        action="store_true",
        help="disable the strip shortcut and solve smooth continuations on switch arcs too",
    )
    cli.add_argument(
        "--check", type=Path, help="recompute and compare a saved JSON answer"
    )
    args = cli.parse_args()
    try:
        doc = read(args.input)
        if args.check is None:
            report = solve(doc, 40 if args.bits is None else args.bits, args.all_arcs)
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            stated = read(args.check)
            if type(stated) is not dict or stated.get("format") != "quota-algebra-1":
                raise ValueError("unrecognized report")
            if args.bits is not None and args.bits != stated.get("bits"):
                raise ValueError("different precision")
            if args.all_arcs and not stated.get("all_arcs"):
                raise ValueError("different arc selection")
            report = solve(doc, stated["bits"], stated["all_arcs"])
            if canonical(report) != canonical(stated):
                raise ValueError("report differs from exact recomputation")
            print("Verified", report["status"], *report["lambda_squared"])
    except (ArithmeticError, KeyError, OSError, TypeError, ValueError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
