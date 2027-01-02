"""Exact costs and optimality ties for a fixed panel of 60 small inventories."""
import argparse
import json
from fractions import Fraction as Q
from itertools import groupby, permutations, product
from math import factorial, isqrt, prod
from pathlib import Path
import sys

from source import instance

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"algorithm"))

from certify import certify, verify
from endpoint import allocate

METHODS = ("ordered", "coordinate", "polished", "input", "reverse")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def panel():
    rows = (HERE/"baselines.txt").read_text("ascii").splitlines()
    require(len(rows) == 61 and rows[0] == "case k q x60:h70 coordinate polished flagged",
            "panel header or length")
    for index, line in enumerate(rows[1:]):
        number, width, degree, raw, cyclic, final, mark = line.split()
        k, q = int(width), int(degree)
        require(int(number) == index and (k, q) == ((2, 4), (3, 3), (4, 2))[index % 3],
                "case number or dimensions")
        sites = [tuple(map(int, z.split(":"))) for z in raw.split(",")]
        require(len(sites) == k*q == len(set(a for a, _ in sites)), "wrong site count")
        require(all(abs(a) <= 20 and 0 <= b < 8 for a, b in sites), "not in strip")
        require(mark in ("0", "1"), "earlier optimality flag")
        yield index, k, q, sites, cyclic, final, int(mark)


def word(labels):
    """Relabel groups by first appearance in the original listing of roots."""
    names = {}
    return "".join(str(names.setdefault(j, len(names)+1)) for j in labels)


def as_word(k, q, rows):
    require(len(rows) == k and all(len(row) == k*q and sum(row) == q
            and all(type(c) is int and c in (0, 1) for c in row) for row in rows),
            "invalid assignment")
    cols = list(zip(*rows, strict=True))
    require(all(sum(col) == 1 for col in cols), "incorrect occurrence totals")
    return word([col.index(1) for col in cols])


def partitions(k, q):
    """Restricted growth words, with each symbol used exactly q times."""
    remaining = [q]*k

    def build(prefix, used):
        if len(prefix) == k*q:
            yield prefix
            return
        for j in range(min(used+1, k)):
            if remaining[j]:
                remaining[j] -= 1
                yield from build(prefix+str(j+1), max(used, j+1))
                remaining[j] += 1
    return tuple(build("", 0))


def maximum(endpoints, mask):
    return max(prod(pair[s] for i, pair in enumerate(endpoints) if mask & (1 << i))
               for s in (0, 1))


def spectrum(k, q, sites, layouts):
    """No rounding. Price is proportional to K squared on this instance."""
    # Each endpoint squared distance is the integer below divided by 25200.
    ends = [(7*(60+a)**2+360*b, 7*(60-a)**2+360*b) for a, b in sites]
    full = maximum(ends, (1 << (k*q))-1)
    peaks = {m: maximum(ends, m) for m in range(1 << (k*q)) if m.bit_count() == q}
    values = {}
    for layout in layouts:
        rows = [0]*k
        for i, j in enumerate(layout):
            rows[int(j)-1] |= 1 << i
        values[layout] = prod(peaks[r] for r in rows)
    require(min(values.values()) >= full, "cost below one")
    return full, values, [Q(y, x) for x, y in ends]


def by_row(k, order, prices=None):
    """Cyclic order, or reverse_load from the earlier strip study."""
    labels, load = [None]*len(order), [1]*k
    for start in range(0, len(order), k):
        packets = list(range(k))
        if prices:
            packets.sort(key=load.__getitem__)
        for i, j in zip(order[start:start+k], packets, strict=True):
            labels[i] = j
            if prices:
                load[j] *= prices[i]
    return word(labels)


def reverse(k, prices):
    u = [1/r for r in prices] if prod(prices) < 1 else prices
    return by_row(k, sorted(range(len(u)), key=lambda i: -u[i]), u)


def residual(k, q, sites):
    """Independently recompute the default, varying only the beta tie order."""
    weights = [Q(4*420*(60+abs(a)), 7*(60+abs(a))**2+360*b) for a, b in sites]
    order = sorted(range(k*q), key=lambda i: -weights[i])
    for groups in product(*(permutations(part) for _, part in groupby(order, weights.__getitem__))):
        load, free, labels = [0]*k, [q]*k, [None]*(k*q)
        for group in groups:
            for i in group:
                j = min((j for j in range(k) if free[j]), key=lambda j: (load[j], j))
                labels[i] = j
                free[j] -= 1
                load[j] += weights[i]
        # Change the input order only inside equal-beta classes and replay
        # the actual solver, undoing this permutation before comparison.
        original = list(range(k*q))
        for part in groups:
            for j, i in zip(sorted(part), part, strict=True):
                original[j] = i
        rows, _ = allocate(instance(k, q, [sites[i] for i in original]))
        inverse = [original.index(i) for i in range(k*q)]
        reordered = [[row[i] for i in inverse] for row in rows]
        require(word(labels) == as_word(k, q, reordered), "tie order disagrees")
        yield word(labels)


def score(index, k, q, sites, cyclic, polished, flagged, layouts):
    full, costs, votes = spectrum(k, q, sites, layouts)
    optimum = min(costs.values())
    winners = [w for w in layouts if costs[w] == optimum]
    require(cyclic == by_row(k, sorted(range(k*q), key=sites.__getitem__)),
            "coordinate sweep disagrees")
    require(costs[polished] <= costs[cyclic] and (not flagged or polished in winners),
            "baseline or earlier optimality claim")
    data = instance(k, q, sites)
    rows, meta = allocate(data)
    ordered = as_word(k, q, rows)
    reserve = list(residual(k, q, sites))
    require(meta["cut"] == -2 and meta["tail"] == k*q and ordered == reserve[0],
            "default differs from the predicted all-reserve branch")
    proof = certify(data, rows, 30, cut=-2)
    _, info, _ = verify(data, proof)
    low, high = info["amplitude_millionths"]
    require(low*low*full <= costs[ordered]*10**12 <= high*high*full,
            "continuous certificate excludes exact cost")
    candidates = dict(ordered=ordered, coordinate=cyclic, polished=polished,
                      input=by_row(k, list(range(k*q))), reverse=reverse(k, votes))
    for flags in ({"adaptive": True}, {"fixed": True}, {"aligned": False}, {"pivots": True}):
        alt, stats = allocate(data, **flags)
        require(stats["path"] == "small" and as_word(k, q, alt) == candidates["input"],
                "small fallback changed")
    if q == 2:
        require(candidates["reverse"] in winners, "reverse pairing missed the optimum")
    return dict(index=index, k=k, q=q, sites=sites, candidates=candidates, counts=costs,
                full=full, best=optimum, example=winners[0], multiplicity=len(winners),
                flagged=flagged, orders=len(reserve), tie_min=min(costs[w] for w in reserve),
                tie_max=max(costs[w] for w in reserve))


def run():
    cache = {}
    for index, k, q, sites, cyclic, polished, marked in panel():
        if k not in cache:
            layouts = partitions(k, q)
            require(len(layouts) == len(set(layouts)) ==
                    factorial(k*q)//(factorial(k)*factorial(q)**k), "partition count")
            cache[k] = layouts
        yield score(index, k, q, sites, cyclic, polished, marked, cache[k])


def price(result, method):
    return result["counts"][result["candidates"][method]]


def details(sample):
    yield ("case k q partitions optima example K2_min flagged orders best_order_K2 "
           "worst_order_K2 "+" ".join(f"{m} {m}_K2" for m in METHODS))
    for z in sample:
        def ratio(v):
            return str(Q(v, z["full"]))
        line = [z["index"], z["k"], z["q"], len(z["counts"]), z["multiplicity"],
                z["example"], ratio(z["best"]), z["flagged"], z["orders"],
                ratio(z["tie_min"]), ratio(z["tie_max"])]
        for m in METHODS:
            line += [z["candidates"][m], ratio(price(z, m))]
        yield " ".join(map(str, line))


def millionths(value):
    m = isqrt((10**12*value.numerator)//value.denominator)
    return m, m+int(m*m*value.denominator < value.numerator*10**12)


def check_sharp():
    """Compare two layouts directly on real roots, with and without ties."""
    tests = 0
    for k in range(2, 13):
        for q in (2, 3, 4):
            d, n = k//2, k*q
            exponent = min(q*d, k*(q//2))
            for distinct in (False, True):
                radii = [Q(1, 3)-(Q(i+1, 10**7) if distinct else 0) for i in range(n)]

                def solve(points):
                    data = {"k": k, "q": q, "sites": [[str(x), 1] for x in points]}
                    rows, meta = allocate(data)
                    require(meta["tail"] == n, "incomplete reserve")
                    as_word(k, q, rows)
                    return [[i for i, c in enumerate(row) if c] for row in rows]

                unsigned = solve(radii)
                chosen = {i for row in unsigned[:d] for i in row}
                roots = [x if i in chosen else -x for i, x in enumerate(radii)]
                require(solve(roots) == unsigned, "decay fill used signs")
                # The comparison spreads the two signs as evenly as possible.
                order = sorted(range(n), key=lambda i: roots[i])
                spread = [order[j::k] for j in range(k)]

                def peak(groups):
                    return prod(max(prod(1+s*roots[i] for i in row) for s in (1, -1))
                                for row in groups)

                gain = peak(unsigned)/peak(spread)
                limit = 2**exponent
                if distinct:
                    require(999*limit < 1000*gain < 1000*limit, "distinct-root gap")
                else:
                    require(gain == limit, "sharp strip ratio")
                tests += 1
    return tests


def summary(sample):
    yield "All costs compared by exact rational squares. Cases numbered from zero."
    yield "k q cases partitions unit_optimum unique_optimum optimal_partitions"
    for k in (2, 3, 4, 0):
        s = [x for x in sample if not k or x["k"] == k]
        yield " ".join(map(str, (k or "all", s[0]["q"] if k else "-", len(s),
            sum(len(z["counts"]) for z in s), sum(z["best"] == z["full"] for z in s),
            sum(z["multiplicity"] == 1 for z in s), sum(z["multiplicity"] for z in s))))
    yield "method opt_k2 opt_k3 opt_k4 total unique unit worst_case K2_over_min2 K_over_min_ppm"
    for m in METHODS:
        hits = [z for z in sample if price(z, m) == z["best"]]
        worst = max(sample, key=lambda z: Q(price(z, m), z["best"]))
        ratio = Q(price(worst, m), worst["best"])
        low, high = millionths(ratio)
        yield " ".join(map(str, (m, *(sum(z["k"] == k for z in hits) for k in (2, 3, 4)),
            len(hits), sum(z["multiplicity"] == 1 for z in hits),
            sum(z["best"] == z["full"] for z in hits), worst["index"], ratio,
            f"[{low},{high}]")))
    yield "method_vs_competitor cheaper tied dearer same_partition"
    for i, m in enumerate(METHODS):
        for c in METHODS[i+1:]:
            l = sum(price(z, m) < price(z, c) for z in sample)
            r = sum(price(z, m) > price(z, c) for z in sample)
            same = sum(z["candidates"][m] == z["candidates"][c] for z in sample)
            yield f"{m}_vs_{c} {l} {len(sample)-l-r} {r} {same}"
    yield f"Earlier polished records flag {sum(z['flagged'] for z in sample)} exact optima."
    yield f"Continuous certificates enclosing the exact ordered cost: {len(sample)}."
    yield f"Orders under equal decay weights: {sum(z['orders'] for z in sample)}."
    changed = [z["index"] for z in sample if z["tie_min"] != z["tie_max"]]
    yield "Cases where reordering ties changes cost: "+", ".join(map(str, changed))+"."
    a = sum(z["best"] == z["tie_max"] for z in sample)
    b = sum(z["best"] == z["tie_min"] for z in sample)
    yield f"Optimal for every such order: {a}. Optimal for at least one: {b}."
    yield f"Checked sharp or near-sharp strip examples: {check_sharp()}."


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    cmd = ap.add_mutually_exclusive_group()
    cmd.add_argument("--case", type=int, choices=range(60), metavar="I",
                     help="print input I as JSON")
    cmd.add_argument("--rows", action="store_true", help="show each plan and rational square")
    cmd.add_argument("--match", action="store_true", help="compare both stored results")
    args = ap.parse_args()
    if args.case is not None:
        _, k, q, sites, *_ = list(panel())[args.case]
        print(json.dumps(instance(k, q, sites), separators=(",", ":")))
        return
    sample = list(run())
    for file, output in (("summary.txt", summary), ("cases.txt", details)):
        if not args.match and (output is details) != args.rows:
            continue
        text = "".join(line+"\n" for line in output(sample))
        if args.match:
            require(text.encode("ascii") == (HERE/file).read_bytes(), file+" has changed")
            print("matched", file)
        else:
            sys.stdout.write(text)


if __name__ == "__main__":
    main()
