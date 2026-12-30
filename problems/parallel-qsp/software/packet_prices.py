"""Verify a supplied split by multiplicities and by continuous norm enclosures."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil
from pathlib import Path

from countcuts_check import binary_log
from profiles_check import parse, trinomials
from verify import integer, read, require


def endpoints(q, grid):
    """Use grid coordinates. The final products cancel all omitted scalings."""
    return tuple((d, c * grid, a * grid**2) for a, c, d in q)


def continuous(types, bits=72, limit=500000, witnesses=None):
    n = sum(z[2] for z in types)
    require(integer(bits, 24) <= 512, "log precision")
    grid = 1 << (bits + 3 * n.bit_length() + 6)
    q = endpoints(trinomials(types), grid)
    factor = grid * grid << bits

    @lru_cache(maxsize=32768)
    def at(j, x):
        a, b, c = q[j]
        return (a * x + b) * x + c

    def enclose(row):
        degree = sum(row)
        if degree == 0:
            return 0, 0, 0
        entries = [(i, m) for i, m in enumerate(row) if m]
        best = None
        possible = set()
        rising = set()
        visited = 0

        def step(x):
            nonlocal best
            v = 0
            for i, m in entries:
                y = at(i, x)
                if not y:
                    return
                v += m * binary_log(y, bits)
            if best is None or v > best:
                best = v
                if witnesses is not None:
                    witnesses[row] = x

        for x in (-grid, 0, grid):
            step(x)
        pending = [(-grid, grid)]
        while pending:
            l, r = pending.pop()
            visited += 1
            require(visited <= limit, "norm subdivision limit")
            if r - l == 1:
                step(l)
                step(r)
                continue
            center = (l + r) // 2
            dl = du = rough = 0
            regular = True
            for i, m in entries:
                a, b, c = q[i]
                x, y = 2 * a * l + b, 2 * a * r + b
                left, right = at(i, l), at(i, r)
                bottom = (
                    left
                    if x >= 0
                    else right
                    if y <= 0
                    else (4 * a * c - b * b) // (4 * a)
                )
                top = max(left, right)
                rough += m * top.bit_length()
                if bottom <= 0:
                    regular = False
                    break
                # When q is away from its vertex and (log q)'' <= 0,
                # derivatives are enclosed just by the two endpoint values.
                if (x >= 0 or y <= 0) and min(x * x, y * y) >= 2 * a * bottom:
                    dl += m * (y * factor // right)
                    du -= m * (-x * factor // left)
                    continue
                dl += m * (x * factor // (top if x >= 0 else bottom))
                du -= m * (-y * factor // (bottom if y >= 0 else top))
            if regular and best is not None and (rough << bits) <= best:
                continue
            if regular and (dl >= 0 or du <= 0):
                if dl >= 0:
                    possible.add(r)
                    rising.add(l)
                else:
                    possible.add(l)
                    rising.add(r)
                continue
            if regular and 2 * max(-dl, du) * (r - l) <= grid * grid:
                # The variation of the base-two log here is at most one tick.
                possible.add(center)
                continue
            if not regular:
                step(center)
                # Every factor attains its maximum at one of the two endpoints.
                price = sum(
                    m * (binary_log(max(at(i, l), at(i, r)), bits) + 2)
                    for i, m in entries
                )
                if best is not None and price <= best:
                    continue
            pending.extend(((l, center), (center, r)))
        for x in possible.difference(rising):
            step(x)
        require(best is not None, "no positive sample")
        # The remaining unit intervals use the Markov bound for degree 2*degree.
        return best, best + 2 * degree + 1, visited

    return lru_cache(None)(enclose)


def convert(lower, upper, bits):
    """Convert a bound on log2(K^2) into a dyadic cost bracket."""
    lower = max(0, lower)
    require(lower <= upper, "norm bounds")
    if lower == upper == 0:
        return Q(1), Q(1)
    shift = ceil(Q(upper, 2 << bits))
    require(shift < 2048, "price exceeds display scale")
    unit = 1 << bits

    def above(t):
        return 2 * (binary_log(t, bits) - bits * unit) >= upper

    def below(t):
        return 2 * (binary_log(t, bits) + 2 - bits * unit) <= lower

    def last(predicate):
        lo, hi = unit, unit << (shift + 1)
        require(not predicate(hi), "bisection")
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if predicate(mid):
                lo = mid
            else:
                hi = mid
        return lo

    return Q(last(below), unit), Q(last(lambda t: not above(t)) + 1, unit)


def decimal(a, high=False, digits=10):
    scale = 10**digits
    u = ceil(a * scale) if high else (a * scale) // 1
    return f"{u // scale}.{u % scale:0{digits}d}"


def verify(doc, spec, check_small=False):
    require(doc["format"] == "pqsp-packets-1" and doc["input"] == spec, "input binding")
    k = integer(spec["k"], 2)
    require(integer(doc["input"]["k"], 2) == k, "thread binding")
    types = parse(spec["types"])
    require(parse(doc["input"]["types"]) == types, "type binding")
    m = tuple(t[2] for t in types)
    n = sum(m)
    require(k <= n, "too many bins")
    p = max(72, n.bit_length() + 60)
    price = continuous(types, p)
    report = {"threads": k, "degree": 2 * n, "cap": ceil(Q(n, k)), "bits": p}
    full = price(m)
    report["full"] = full
    for tag in ("balanced", "cyclic", "opposite"):
        rows = doc[tag]
        require(type(rows) is list and len(rows) == k, "bin count")
        for row in rows:
            require(type(row) is list and len(row) == len(types), "row width")
            require(sum(integer(v, 0) for v in row) <= report["cap"], "capacity")
        require(tuple(map(sum, zip(*rows, strict=True))) == m, "factor identity")
        if tag == "cyclic":
            start = 0
            for count, block in zip(m, zip(*rows, strict=True), strict=True):
                for index, value in enumerate(block):
                    expected = (start + count + k - 1 - index) // k - (
                        start + k - 1 - index
                    ) // k
                    require(value == expected, "cyclic baseline")
                start += count
        bounds = [price(tuple(row)) for row in rows]
        lo = sum(a for a, _, _ in bounds) - full[1]
        hi = sum(b for _, b, _ in bounds) - full[0]
        # Identical fractions at every root type, including empty types.
        if all(all(k * x == y for x, y in zip(row, m, strict=True)) for row in rows):
            lo = hi = 0
        a, b = convert(lo, hi, p)
        report[tag] = {
            "squared_log": [max(0, lo), hi],
            "K": [decimal(a), decimal(b, True)],
            "trials": [ceil(73780 * z**4) for z in (a, b)],
            "norms": bounds,
        }
    # Select by the proved upper bounds on log2(K^2), before decimal rounding.
    report["recommended"] = min(
        ("balanced", "cyclic", "opposite"), key=lambda t: report[t]["squared_log"][1]
    )
    if check_small:
        from countcuts_check import Reader

        old = Reader(types, p)
        for r in [m] + [
            tuple(row)
            for name in ("balanced", "cyclic", "opposite")
            for row in doc[name]
        ]:
            x, y = old.enclose(r)
            lo, hi, _ = price(r)
            require(
                max(lo, x) <= min(hi, y), "independent critical polynomial comparison"
            )
    return report


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("input", type=Path)
    a.add_argument("proof", type=Path)
    a.add_argument(
        "--cross",
        action="store_true",
        help="also isolate critical intervals by clearing denominators",
    )
    args = a.parse_args()
    print(verify(read(args.proof), read(args.input), args.cross))
