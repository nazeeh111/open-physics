"""Certify quantiles, real factor norms and optimal small balanced partitions."""

from functools import lru_cache
from itertools import product
from math import asin, atan, pi, prod, sqrt

from certify import Box, F, box, check, records
from flatlaw import law, root

BASE = 10**6
GRID = 2**58
R = F(3, 5)


def small_atan(x):
    """Alternating series at a rational argument of modulus at most 1/3."""
    x = F(x)
    check(abs(x) <= F(1, 3), "arctangent range")
    a = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(22))
    b = a + x**45 / 45
    return Box(min(a, b), max(a, b))


HALF = small_atan(F(1, 5)) + small_atan(F(3, 11))
PI = 4 * (HALF + small_atan(F(1, 3)))


def point_atan(x):
    if x < 0:
        return -point_atan(-x)
    if x > 1:
        return PI / 2 - point_atan(1 / x)
    v = x * 2**62
    left = int(v // 1)
    lo, hi = F(left, 2**62), F(left + 1, 2**62)
    def lower_range(t):
        if t <= F(1, 3):
            return small_atan(t)
        if t > 1:
            return PI / 4 + small_atan((t - 1) / (1 + t))
        return HALF + small_atan((2 * t - 1) / (2 + t))
    return Box(lower_range(lo).lo, lower_range(hi).hi)


def arctan(x):
    return Box(point_atan(x.lo).lo, point_atan(x.hi).hi)


def quantile(alpha, target):
    """Float candidate, followed by exact signs on the rounding cell."""
    a = float(alpha.lo)
    r = float(R)
    lo, hi = -r, r
    for _ in range(43):
        x = (lo + hi) / 2
        angle = asin(x / r)
        phase = atan(a * x / sqrt(r * r - x * x))
        if .5 + (angle - a * phase) / (pi * (1 - a)) < float(target):
            lo = x
        else:
            hi = x
    candidate = round(BASE * (lo + hi) / 2)
    for side in (-1, 1):
        x = F(2 * candidate + side, 2 * BASE)
        y = x / root(R * R - x * x)
        sign = (arctan(y) - alpha * arctan(alpha * y)
                - (target - F(1, 2)) * PI * (1 - alpha)).sign()
        check(sign == side, "quantile bracket")
    return candidate


def norm_bounds(sites, counts):
    """Integer bounds for the norm after each linear factor is scaled equally."""
    pairs = [(s * GRID, c) for s, c in zip(sites, counts) if c]
    def value(x):
        return prod(abs(x - s)**c for s, c in pairs)

    low = high = max(value(-BASE * GRID), value(BASE * GRID))
    for (lo, _), (hi, _) in zip(pairs, pairs[1:]):
        while hi - lo > 1:
            t = (lo + hi) // 2
            # Sign of the logarithmic derivative times a positive common factor.
            gaps = [t - s for s, _ in pairs]
            common = prod(map(abs, gaps))
            sign = sum(c * (common // gap) for gap, (_, c) in zip(gaps, pairs))
            if sign > 0:
                lo = t
            else:
                hi = t
        low = max(low, value(lo), value(hi))
        high = max(high, prod(max(abs(lo - s), abs(hi - s))**c for s, c in pairs))
    check(0 < low <= high and 10**12 * (high - low) < low, "norm enclosure")
    return low, high


def solve(k, sites, counts):
    n = sum(counts)
    q, s = divmod(n, k)
    sizes = (q + 1,) * s + (q,) * (k - s)
    patterns = {d: [] for d in sizes}
    for p in product(*(range(min(sizes[0], c) + 1) for c in counts)):
        if sum(p) in patterns:
            patterns[sum(p)].append((p, *norm_bounds(sites, p)))

    @lru_cache(None)
    def visit(remain, step):
        if step == k:
            check(sum(remain) == 0, "degree")
            return 1, 1, 1, ()
        best_lo, best_hi, ways = None, None, 0
        for p, lo, hi in patterns[sizes[step]]:
            if any(c > r for c, r in zip(p, remain)):
                continue
            rest = tuple(r - c for c, r in zip(p, remain))
            lower, upper, number, witness = visit(rest, step + 1)
            ways += number
            if best_lo is None or lo * lower < best_lo:
                best_lo = lo * lower
            if best_hi is None or hi * upper < best_hi:
                best_hi = hi * upper
                best = (p,) + witness
        check(ways > 0, "infeasible partial state")
        return best_lo, best_hi, ways, best

    lo, hi, ways, witness = visit(tuple(counts), 0)
    denominator, ceiling = norm_bounds(sites, counts)
    check(tuple(map(sum, witness)) == sizes, "factor sizes")
    check(list(map(sum, zip(*witness))) == counts, "factor totals")
    ratio = Box(F(lo, ceiling), F(hi, denominator)).rounded(6)
    return {"n": n, "k": k, "q": q, "sites": sites, "counts": counts,
            "ways": ways, "ratio": ratio, "witness": list(map(list, witness))}


def sample(n, k, marked=False):
    _, a, b = law(R, F(4, 5))
    atoms = (n * a.lo) // 2
    check(atoms == (n * a.hi) // 2, "atom counts")
    d = n - 2 * atoms
    poles = [quantile(a, F(2 * j + 1, 2 * d)) for j in range(d)]
    atom = int(F(b.rounded(6)) * BASE)
    sites = [-atom, *poles, atom]
    counts = [atoms] + [1] * d + [atoms]
    if marked:
        sites = [-BASE, *sites, BASE]
        counts = [1, atoms - 1] + [1] * d + [atoms - 1, 1]
    check(all(x < y for x, y in zip(sites, sites[1:])), "distinct sites")
    record = solve(k, sites, counts)
    record["marked"] = marked
    return record


def curves(record):
    check(record["n"] == 15 and record["marked"], "curve input")
    sites = record["sites"]
    rows = [record["counts"], *record["witness"]]
    xs = sorted(set(sites + list(range(-BASE, BASE + 1, BASE // 100))))
    data = {}
    lines = []
    for counts, key in zip(rows, ("whole", "first", "middle", "last")):
        lo, hi = norm_bounds(sites, counts)
        pts = []
        for x in xs:
            value = prod((GRID * abs(x - t))**m for t, m in zip(sites, counts))
            y = Box(F(value, hi), F(value, lo))
            pts.append((Box(F(x, BASE)).rounded(6), y.rounded(6)))
        data[key] = pts
        lines.append(r"\def" + chr(92) + key + "coords{")
        for j in range(0, len(pts), 4):
            lines.append(" ".join("(" + x + "," + y + ")" for x, y in pts[j:j + 4]))
        lines.append("}")
    print("normalized absolute values", len(xs) * len(data))
    return data, "\n".join(lines)


def main():
    rows = [sample(n, k, marked) for n, k, marked in
            ((10, 2, False), (13, 3, False), (15, 3, True), (20, 4, False))]
    table = [r"\begin{tabular}{r r r c r r}", r"\toprule",
             r"$n$ & $k$ & $q$ & Endpoints inserted & Assignments & $K_k$ \\",
             r"\midrule"]
    for r in rows:
        print("degree", r["n"], "width", r["k"], "assignments", r["ways"],
              "minimum", r["ratio"])
        table.append(" & ".join([str(r["n"]), str(r["k"]), str(r["q"]),
            "Yes" if r["marked"] else "No", f'{r["ways"]:,}', r["ratio"]]) + r" \\")
    table.extend([r"\bottomrule", r"\end{tabular}"])
    data, plot = curves(rows[2])
    records(__doc__, "samples.json", {"denominator": BASE, "samples": rows, "curve": data},
            {"samples-table.tex": "\n".join(table), "partition-data.tex": plot})


if __name__ == "__main__":
    main()
