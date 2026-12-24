"""Independent rational checks for Section 8.5."""

from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import gzip
import json

ROOT = Path(__file__).resolve().parent.parent
M, DEN = 10**8, 10**11
START, STOP = 20_000_000, 99_950_000
TARGET = F(2, 10**14)
Q = 1 << 150


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(file):
    with gzip.open(file) as f:
        return json.load(f)


def h0(s, upper):
    """H(sqrt(s)), via exact half angle reduction and geometric remainder."""
    check(0 <= s < 1, "domain of H")
    factor = 1
    while 8 * s > 1:
        r = isqrt(((1 - s) * Q**2).__floor__())
        check(F(r, Q) ** 2 <= 1 - s < F(r + 1, Q) ** 2, "root")
        # decreasing in the root on both factors
        w = 1 + F(r if upper else r + 1, Q)
        factor *= 2 / w
        s /= w * w
        u = s * Q
        s = F(u.__ceil__() if upper else u.__floor__(), Q)
    # H0(s) = sum_{k=0}^infty s^k / (2k+1).
    # Horner with outward rounding at 150 bits after every step.
    y = F(1, 91) / (1 - s) if upper else 0
    for k in reversed(range(45)):
        u = Q * (F(1, 2 * k + 1) + s * y)
        y = F(u.__ceil__() if upper else u.__floor__(), Q)
    return factor * y


def test_corner(edge, low, j):
    eta = F(1, 10**j)
    x, z = F(edge, M) - 2 * eta, F(low, M) - 2 * eta
    s = x * x + z * z
    check(0 < x <= z and s < 1, "shifted coordinates")
    H, Hhi = (h0(s, u) for u in [False, True])
    # Secant from the subtraction identity, no division by x-z.
    D, Dhi = (h0(((z - x) / (1 - x * z)) ** 2, u) / (1 - x * z) for u in [False, True])
    lo, hi = H - Dhi, Hhi - D
    m, mhi = (eta * ((1 - 1 / t) / s - F(1, 2)) for t in [H, Hhi])
    check(hi >= lo and mhi >= m, "enclosure direction")
    check(
        (lo > 0 or hi < 0) and (m >= TARGET or mhi < TARGET), "ambiguous sign or budget"
    )
    return lo, m


def slabs(boxes):
    """Count open cells between successive abscissas with event differences."""
    cuts = sorted(
        {START, STOP} | {z for box in boxes for z in box[2:] if START < z < STOP}
    )
    for a, b in zip(cuts, cuts[1:]):
        events = Counter({0: 0, M: 0})
        for l, r, s, t in boxes:
            if s <= a and b <= t:
                events[l] += 1
                events[r] -= 1
        n = 0
        for e in sorted(events):
            n += events[e]
            if n == 0:
                break
        check(e > 0, "gap at x=0")
        yield a, b, e


def corners(boxes):
    plan = list(slabs(boxes))
    corner_list = [(e, a) for a, b, e in plan if e < b]
    print("Slabs, support corners:", len(plan), len(corner_list))
    check((len(plan), len(corner_list)) == (250, 129), "slabs")
    good, reject, one_size = [], Counter(), Counter()
    for e, a in corner_list:
        check(M // 200 < e < a and e * e + a * a < M * M, "unshifted corner")
        first = None
        for j in range(8, 12):
            lo, m = test_corner(e, a, j)
            if lo > 0 and m >= TARGET:
                one_size[j] += 1
                if first is None:
                    first = (lo, m, j, e, a)
            elif first is None:
                reject["secant" if lo < 0 else "budget"] += 1
        check(first is not None, "failed corner")
        good.append(first)
    counts = Counter(item[2] for item in good)
    print(
        "Selected j:",
        counts,
        "prior rejected tests:",
        reject,
        "pass independent of selection:",
        one_size,
    )
    check(counts == {8: 113, 9: 8, 10: 5, 11: 3}, "j counts")
    for i, label in enumerate(("H-D", "eta*m")):
        lo, m, j, e, a = min(good, key=lambda d: d[i])
        print(
            "Least " + label + " lower bound at",
            (e, a, j),
            "rounded down (10^-24 units):",
            (lo * 10**24).__floor__(),
            (m * 10**24).__floor__(),
        )
    for lo, m, j, e, a in good:
        if j == 11:
            print(
                "Tiny offsets:",
                (e, a),
                "H-D lower at j=11",
                float(lo),
                "lower at j=10",
                float(test_corner(e, a, 10)[0]),
            )
    check(one_size[8] < len(corner_list), "fixed large shift control")
    check(
        test_corner(20_000_000, 20_000_000, 8)[0] < 0,
        "diagonal negative secant control",
    )
    try:
        list(slabs([b for b in boxes if b[0] != 0]))
    except ValueError as exc:
        check("gap at x=0" in str(exc), "gap control")
    else:
        raise ValueError("missing axis rectangles accepted")
    print("Gapped cover and negative diagonal secant controls rejected.")


def atom_headers():
    output = {}
    for p in sorted((ROOT / "grams").glob("T*.gz")):
        d = read(p)
        C = d["coefficients"]
        check(
            d["id"] == p.stem and len(C) == 8 + 14 + 1 and C[13] == C[20] == 0,
            "tail order",
        )
        check(
            d["common"] > 0 and len(d["bounds"]) == 1 and 0 <= d["bounds"][0] < M,
            "tail header",
        )
        output[p.stem] = (F(C[22], d["common"]), d["bounds"][0])
    check(
        len(output) == 9 and all(v[0] > 0 for v in output.values()),
        "9 positive tail coefficients",
    )
    return output


def tail_bound(terms, box, V, column=2):
    l, r, a, b = box
    check(
        len(V) == 4 and all(len(v) == 3 * len(terms) + 24 for v in V), "four vertices"
    )
    check(
        all(v[-23] >= 0 and v[-22] >= 0 and v[-21] >= 0 for v in V), "xi beta g signs"
    )
    for j, (c, p) in enumerate(terms):
        check(b <= p or p <= a, "crossed pivot")
        for arc in (a, b):
            q = min(F(M + p, M + arc), F(M - p, M - arc))
            check(
                0 < q <= 1 and q * (M + arc) <= M + p and q * (M - arc) <= M - p,
                "scaling",
            )
        for v in V:
            a0, a1, a2 = v[3 * j : 3 * j + 3]
            check(min(a0, a2) >= 0 and a0 * a2 >= a1 * a1, "indefinite moment")
    # Independent common-denominator evaluation in integer mesh units.
    th = max(
        sum(max(c, 0) * v[3 * j + column] for j, (c, _) in enumerate(terms)) for v in V
    )
    X = max(v[-23] for v in V)
    B = max(v[-22] for v in V)
    h = (
        2 * th * (3 * M * M + 2 * r * M + 3 * r * r) * M * M
        + 9 * B * (M + r) ** 2 * (M + b) ** 2
        + 6 * X * r * r * M * M
    ) / (4 * DEN * M**4)
    check(isinstance(h, F), "exact tail bound")
    return h


def tails(groups):
    header = atom_headers()
    summary = []
    wrong_column = Counter()
    for tag, g in groups.items():
        if g["kind"] != "T":
            continue
        terms = [header[name] for name in g["atoms"]]
        for i, (box, V) in enumerate(g["rectangles"], 1):
            h = tail_bound(terms, box, V)
            check(0 <= h <= F(1, 5), "budget bound")
            summary.append((h, tag, i, box))
            if tail_bound(terms, box, V, 0) > F(1, 5):
                wrong_column[tag] += 1
    h, tag, i, box = max(summary)
    print(
        "Tail count, maximum upper bound, group, 1-based index and box:",
        len(summary),
        h,
        float(h),
        tag,
        i,
        box,
    )
    print(
        "Over-budget count using moment a instead of d':",
        sum(wrong_column.values()),
        dict(wrong_column),
    )
    check(len(summary) == 280 and wrong_column, "tail controls")
    g = groups[tag]
    terms = [header[name] for name in g["atoms"]]
    V = g["rectangles"][i - 1][1]
    for index, value in [(-22, DEN), (-23, 100000 * DEN)]:
        mod = [v[:] for v in V]
        mod[0][index] = value
        check(tail_bound(terms, box, mod) > F(1, 5), "inflated coefficient accepted")
    bad = [v[:] for v in V]
    bad[-1][2] = 0
    bad[-1][1] = 1
    try:
        tail_bound(terms, box, bad)
    except ValueError as exc:
        check("indefinite moment" in str(exc), "indefinite control")
    else:
        raise ValueError("invalid moment accepted")
    print("Inflated beta and xi at one vertex and indefinite moment controls rejected.")


def main():
    groups = {p.stem: read(p) for p in sorted((ROOT / "tiles").glob("*.gz"))}
    cat = Counter()
    boxes = []
    for tag, g in groups.items():
        check(
            tag[0] == g["kind"] and len(g["atoms"]) == len(set(g["atoms"])),
            "tile labels",
        )
        cat[g["kind"]] += len(g["rectangles"])
        for bb, _ in g["rectangles"]:
            l, r, a, b = bb
            check(
                0 <= l < r < M and START <= a < b <= STOP and r * r + b * b < M * M,
                "tile bounds",
            )
            boxes.append(tuple(bb))
    check(
        len(set(boxes)) == len(boxes) == 1753 and cat == {"B": 992, "U": 481, "T": 280},
        "box census",
    )
    print("Groups and rectangle census:", len(groups), cat)
    tails(groups)
    corners(boxes)


if __name__ == "__main__":
    main()
