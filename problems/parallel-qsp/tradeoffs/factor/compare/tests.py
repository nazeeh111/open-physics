"""Exhaustive small exact comparisons and deliberately malformed covers."""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from random import Random

from crossing import complete
from cut import solve
from oddgap import proposal
from shared import HERE, cases, lc, need, sites


def brute(w, m):
    """Enumerate labeled assignments, every subset and every relevant quota.

    Endpoint ratios are powers of a common base. Work in integer exponents.
    """
    n, total = len(w), sum(w)
    floor = max(0, total)
    choices = [
        (sum(1 << i for i in selection), sum(w[i] for i in selection))
        for selection in combinations(range(n), m)
    ]
    optimum = min(max(floor, s, total - s) for _, s in choices)
    certificates = []
    for g in range(1, (1 << n) - 1):
        lower = [10**6] * (m + 1)
        upper = [-(10**6)] * (m + 1)
        for mask, score in choices:
            size = (mask & g).bit_count()
            lower[size] = min(lower[size], score)
            upper[size] = max(upper[size], score)
        for d in range(m):
            value = min(min(lower[: d + 1]), total - max(upper[d + 1 :]))
            if value > floor:
                need(value == optimum, "useful cut was not tight")
                certificates.append((g, d))
    return optimum, certificates


def exact_lists():
    gen = Random(19043)
    count = groups = yes = missed = 0
    outcomes = Counter()
    r = F(9, 8)
    for n in range(2, 9):
        if n < 7:
            vectors = combinations_with_replacement(range(-2, 3), n)
        else:
            vectors = [tuple(gen.randrange(-5, 6) for _ in range(n)) for _ in range(14)]
        if n == 6:
            vectors = [*vectors, (-5, -3, -1, 1, 3, 5), (-5, -5, -1, 1, 5, 5)]
        for vector in vectors:
            w = list(vector)
            gen.shuffle(w)
            labels = list(dict.fromkeys(w))
            z = [((r**j - 1) / (r**j + 1), 0, w.count(j)) for j in labels]
            for m in range(1, n):
                optimum, good = brute(w, m)
                count += 1
                groups += ((1 << n) - 2) * m
                result = complete(z, m)
                need(len(good) <= 1 and bool(good) == (result is not None), "wrong decision")
                if not good:
                    missed += optimum > max(0, sum(w))
                    continue
                yes += 1
                row, cover = result
                mask = sum(
                    1 << i for i, value in enumerate(w) if labels.index(value) in cover["group"]
                )
                need(good == [(mask, cover["cut"])], "wrong group")
                s = sum(a * b for a, b in zip(row, labels, strict=True))
                need(sum(row) == m and max(s, sum(w) - s) == optimum, "wrong minimizer")
                outcomes["equal" if 2 * m == n else "unequal"] += 1
                if 2 * m == n:
                    alt, proof = proposal(z)
                    need(proof == cover, "odd gap disagrees")
                    value = sum(a * b for a, b in zip(alt, labels, strict=True))
                    need(value == optimum, "gap minimizer")
    print("degree problems", count, "subset-quota pairs", groups)
    print("strict certificates", yes, sorted(outcomes.items()), "nonunit misses", missed)


def expect_bad(f):
    try:
        f()
    except ValueError:
        return
    raise ValueError("bad proof accepted")


def controls(folder):
    tested = 0
    for name, doc, _, _, _ in cases():
        if not name.startswith(("skew-", "odd-", "heat-", "lattice-")):
            continue
        raw = lc.read(folder / f"{name}.json")
        if name.startswith("lattice-"):
            need(solve(doc) is None, "false positive")
            expect_bad(lambda doc=doc, raw=raw: lc.verify(doc, raw["adapted"], exact=True))
            continue
        new = solve(doc, raw["polish"])
        need(new is not None, "missing quota")
        z = sites(doc)[0]
        need(lc.verify(doc, new, exact=True)["lo"] > 1, "trivial bound")
        need(new["row"] in [row for _, row in raw["polish"]["slots"]], "different row")
        tested += 1
        if name != "odd-7":
            continue
        for defect in ("group", "quota", "probes", "zero", "label", "row"):
            c = deepcopy(new)
            if defect == "group":
                c["cover"]["group"].pop()
            elif defect == "quota":
                c["cover"]["cut"] -= 1
            elif defect == "probes":
                c["cover"]["trees"][0].reverse()
            elif defect == "zero":
                c["cover"]["trees"][0][0] = str(z[0][0])
            elif defect == "label":
                c["input"] = "different"
            else:
                c["row"][0] += 1
            expect_bad(lambda doc=doc, c=c: lc.verify(doc, c, exact=True))
        bad = deepcopy(raw["polish"])
        bad["witnesses"].pop()
        expect_bad(lambda doc=doc, bad=bad: solve(doc, bad))
    print("checked imported allocations", tested, "and negative controls")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=HERE / "records")
    args = ap.parse_args()
    exact_lists()
    controls(args.root)
