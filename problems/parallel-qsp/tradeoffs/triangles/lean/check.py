"""Check the Lean transcript and the two mathematical certificate formats.

The exhaustive finite comparisons need only the Python standard library.
The optional solver exercise reads the indicated neighboring source tree.
No system dependencies or intermediate data files are written.
"""

import re
import sys
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def audit(name="Triangle"):
    module = name
    source = (HERE / (name + ".lean")).read_text(encoding="utf-8")
    log = (HERE / (name + ".log")).read_text(encoding="utf-8").splitlines()
    names = re.findall(r"^theorem ([A-Za-z0-9'_]+)", source, re.M)
    prints = re.findall(r"^#print axioms ([A-Za-z0-9'_]+)", source, re.M)
    require(bool(names) and names == prints and len(set(names)) == len(names), "declarations")
    # Ordinary prose in docstrings can use words that are also Lean tactics.
    # Kernel dependency reports below are the separate semantic check.
    code = re.sub(r"/-[!-].*?-/", "", source, flags=re.S)
    require(
        not re.search(
            r"\b(sorry|admit|axiom|native_decide|nativeDecide|set_option|unsafe)\b", code
        ),
        "unexpected tactic",
    )
    for name, line in zip(names, log, strict=True):
        head = "'TrianglePrice." + name + "' "
        if line == head + "does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(head) + r"depends on axioms: \[([^\]]+)\]", line)
        require(match is not None, line)
        require(
            set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line
        )
    print(module, len(names), "theorems with standard Lean dependencies")


def area(a, b, c):
    x, y = a
    u, v = b
    r, s = c
    return (u - x) * (s - y) - (v - y) * (r - x)


def corners(a, b, c):
    return tuple(x + y - z for x, y, z in zip(a, b, c, strict=True))


def full_test(domain, q):
    values = [
        {p: f(*p) for p in domain}
        for f in (
            lambda x, y: (2 * x + y) ** 2,
            lambda x, y: max(2 * x - y, -x + 3 * y, 3 - x),
            lambda x, y: 7 * x * x + 3 * y * y - 4 * x * y,
            lambda x, y: x * x + (y - q) ** 2,
            lambda x, y: abs(3 * x - 4 * y + q),
        )
    ]
    trials = sectors = passing = 0
    for a, b, c in combinations(sorted(domain), 3):
        d = area(a, b, c)
        require(abs(d) <= q * q, "area bound")
        if abs(d) != 1:
            continue
        edges = [
            (x, y, z, corners(x, y, z))
            for x, y, z in ((a, b, c), (b, c, a), (c, a, b))
            if corners(x, y, z) in domain
        ]
        weights = []
        for p in domain:
            u, v, w = area(p, b, c) * d, area(p, c, a) * d, area(p, a, b) * d
            require(u + v + w == 1 and min(u, v, w) >= -q * q, "integer coordinates")
            if min(u, v, w) < 0:
                active = [j for j, x in enumerate((u, v, w)) if x > 0]
                if len(active) == 2:
                    neg = 3 - sum(active)
                    e = [a, b, c]
                    require(
                        corners(e[active[0]], e[active[1]], e[neg]) in domain, "missing flip"
                    )
                    sectors += 1
            weights.append((p, u, v, w))
        for f in values:
            loss = max([0] + [f[x] + f[y] - f[z] - f[t] for x, y, z, t in edges])
            worst = max(u * f[a] + v * f[b] + w * f[c] - f[p] for p, u, v, w in weights)
            require((worst == 0) == (loss == 0), "local equivalence")
            require(0 <= worst <= q * q * loss, "approximate estimate")
            trials += 1
            passing += loss == 0
    return trials, sectors, passing


def finite():
    totals = Counter()
    for q in range(1, 5):
        square = {(x, y) for x in range(q + 1) for y in range(q + 1)}
        domains = [
            square,
            {p for p in square if sum(p) <= q},
            {p for p in square if 1 <= sum(p) <= q + 1 and p[0] > 0},
        ]
        for domain in domains:
            t, s, p = full_test(domain, q)
            totals.update(checks=t, sectors=s, supports=p)
    # Omitting unimodularity gives an actual false positive.
    a, b, c = (0, 0), (2, 0), (0, 2)
    poly = {(x, y) for x in range(3) for y in range(3 - x)}
    require(
        all(corners(x, y, z) not in poly for x, y, z in ((a, b, c), (b, c, a), (c, a, b))),
        "control",
    )

    def sq(p):
        return p[0] ** 2 + p[1] ** 2

    m = (1, 0)
    require(m in poly and 2 * sq(m) < sq(a) + sq(b), "strict failure at (1,0)")
    print("finite convex checks", dict(totals))


def norm_range(row, bits=196):
    """Enclose the exact maximum for roots -1, 0, 1 by rational arithmetic.

    Away from the sites the derivative vanishes where
    N*x*x + (c-a)*x - b = 0. An inactive site can still maximize.
    Include the two endpoints and zero unconditionally.
    """
    a, b, c = row
    d = sum(row)
    if not d:
        return Q(1), Q(1)
    scale = 1 << bits
    delta = (c - a) ** 2 + 4 * d * b
    u = isqrt(delta * scale * scale)
    boxes = [(Q(i), Q(i)) for i in (-1, 0, 1)]
    for sign in (-1, 1):
        l, r = sorted(Q((a - c) * scale + sign * (u + h), 2 * d * scale) for h in (0, 1))
        l, r = max(l, Q(-1)), min(r, Q(1))
        if l <= r:
            boxes.append((l, r))
    lows = []
    highs = []
    for l, r in boxes:
        t = (l + r) / 2
        lows.append(prod(abs(t - z) ** i for z, i in zip((-1, 0, 1), row, strict=True)))
        highs.append(
            prod(
                max(abs(l - z), abs(r - z)) ** i for z, i in zip((-1, 0, 1), row, strict=True)
            )
        )
    return max(lows), max(highs)


def log_pair(v):
    """A rational enclosure for log(v), with explicit series remainder."""
    n = 0
    while v > 2:
        v /= 2
        n += 1
    while v < 1:
        v *= 2
        n -= 1

    def atanh(x):
        y = (x - 1) / (x + 1)
        p = 2 * sum(y**i / i for i in range(1, 105, 2))
        return p, p + 2 * y**105 / (105 * (1 - y * y))

    # Keep the certificate arithmetic small for products with huge denominators.
    den = 1 << 142
    t = v * den
    a = atanh(Q(t.numerator // t.denominator, den))[0]
    b = atanh(Q(-((-t.numerator) // t.denominator), den))[1]
    l, h = atanh(Q(2))
    return a + min(n * l, n * h), b + max(n * l, n * h)


def tie_key(plan):
    """An exact equality proof by rational peaks and powers of reflected rows."""
    result = Counter()
    value = Q(1)
    for row in plan:
        a, b, c = row
        if not a or not c:
            value *= 2 ** (a + c)
            continue
        disc = (c - a) ** 2 + 4 * sum(row) * b
        root = isqrt(disc)
        if root * root == disc:
            pts = [Q(a - c + sign * root, 2 * sum(row)) for sign in (-1, 1)]
            value *= max(abs(x + 1) ** a * abs(x) ** b * abs(x - 1) ** c for x in pts)
        else:
            d = gcd(*row)
            key = min(row, row[::-1])
            result[tuple(t // d for t in key)] += d
    return value, result


def independent_minimum(counts, rows, selected, chosen_high, number):
    """Order the rows in each candidate and recover its orbit size."""
    target = tie_key(selected)
    read = 0
    for plan in combinations_with_replacement(rows, len(selected)):
        if tuple(map(sum, zip(*plan, strict=True))) != counts:
            continue
        reps = Counter(plan)
        read += factorial(len(plan)) // prod(factorial(t) for t in reps.values())
        if prod(rows[w][0] for w in plan) >= chosen_high:
            continue
        require(tie_key(plan) == target, ("unresolved optimum", selected, plan))
    require(read == number, "orbit and dynamic-program counts disagree")


def compare(problem, doc, result):
    k, q = problem["k"], problem["q"]
    counts = tuple(r[1] for r in problem["sites"])
    rad = Q(problem.get("radius", q))
    rows = {}
    for x in range(q + 1):
        for y in range(q - x + 1):
            row = (x, y, q - x - y)
            if all(
                0 <= a <= m and abs(a - Q(m, k)) <= rad
                for a, m in zip(row, counts, strict=True)
            ):
                rows[row] = norm_range(row)
    current = {(0, 0, 0): (Q(1), Q(1), 1)}
    for _ in range(k):
        nxt = {}
        for key, (l, h, ctr) in current.items():
            for row, (a, b) in rows.items():
                t = tuple(x + y for x, y in zip(key, row, strict=True))
                if any(x > y for x, y in zip(t, counts, strict=True)):
                    continue
                if t in nxt:
                    left, right, num = nxt[t]
                    nxt[t] = min(left, l * a), min(right, h * b), num + ctr
                else:
                    nxt[t] = l * a, h * b, ctr
        current = nxt
    low, high, num = current[counts]
    baseL, baseH = norm_range(counts)
    selected = []
    for item in result["rows"]:
        selected += [tuple(item["counts"])] * item["times"]
    require(len(selected) == k and len(set(selected)) <= 3, "compressed size")
    require(tuple(map(sum, zip(*selected, strict=True))) == counts, "inventory")
    chosenL = prod(rows[w][0] for w in selected)
    chosenH = prod(rows[w][1] for w in selected)
    independent_minimum(counts, rows, selected, chosenH, num)
    if result["exact_choice"]:
        require(chosenL <= high and chosenH >= low, "false exact claim")
    scale = 1 << result["log_K"]["denominator_power"]
    for key, x, y in (("minimum", low, high), ("chosen", chosenL, chosenH)):
        l, h = result["log_K"][key]
        a, b = log_pair(max(Q(1), x / baseH))[0], log_pair(y / baseL)[1]
        require(l <= h and h - l <= scale >> doc["bits"], "reported width")
        require(l <= b * scale and a * scale <= h, (key, "disjoint independent enclosure"))
    return num


def close_tie(search, checker):
    """Two possible pairings whose gap is tiny but nonzero."""
    e = Q(1, 10**20)
    p = {"k": 2, "q": 2, "sites": [["-1e-20", 1], [0, 2], ["1e-20", 1]]}
    # x^2 paired with x^2 - e^2 has unit ratio by evaluation at either endpoint.
    # The other pairing x*(x+e), x*(x-e) instead costs (1+e)/(1-e).
    alternate = (1 + e) / (1 - e)
    for bits in (8, 48, 96):
        doc = search.solve(p, bits)
        report = checker.verify(p, doc)
        rows = sorted(tuple(u["counts"]) for u in report["rows"])
        opt = rows == [(0, 2, 0), (1, 0, 1)]
        require(opt or rows == [(0, 1, 1), (1, 1, 0)], "unexpected pairing")
        factor = Q(1) if opt else alternate
        require(not report["exact_choice"] or opt, "false decision at small gap")
        scale = 1 << report["log_K"]["denominator_power"]
        l, h = report["log_K"]["minimum"]
        require(l <= 0 <= h and h - l <= scale >> bits, "interval excludes unit")
        l, h = report["log_K"]["chosen"]
        low, high = log_pair(factor)
        require(l <= high * scale and low * scale <= h, "chosen interval")
        print("close pairing", bits, report["criterion"], "unit plan", opt)


def solver(path):
    sys.path.insert(0, str(Path(path).resolve()))
    import triangle as search
    import triangle_check as checker

    result = Counter()
    examples = [
        (3, 2, (1, 3, 2), None),
        (4, 3, (5, 3, 4), None),
        (5, 4, (9, 6, 5), "3/2"),
        (4, 4, (7, 4, 5), 1),
        (3, 5, (3, 6, 6), None),
        (2, 6, (5, 1, 6), "3/2"),
        (5, 5, (13, 5, 7), None),
        (4, 6, (6, 5, 13), 2),
        (3, 7, (5, 9, 7), None),
    ]
    for k, q, m, radius in examples:
        p = {"k": k, "q": q, "sites": [[r, c] for r, c in zip((-1, 0, 1), m, strict=True)]}
        if radius is not None:
            p["radius"] = radius
        doc = search.solve(p, 24)
        report = checker.verify(p, doc)
        tables = compare(p, doc, report)
        label = report.get("criterion", doc.get("claim"))
        result[label] += 1
        result["ordered tables"] += tables
        if "vertices" in doc:
            require(report["row_norms"] <= 6, "too many row tests")
            bad = dict(doc, vertices=[[0, 0]] * 3)
        else:
            bad = dict(doc, choice=[[0, 0, k]])
        try:
            checker.verify(p, bad)
        except ValueError:
            result["bad proofs rejected"] += 1
        else:
            raise ArithmeticError("corrupt proof accepted")
    print(checker.FORMAT, dict(result))
    if checker.FORMAT == "count-triangle-2":
        close_tie(search, checker)
        p = {"k": 4, "q": 16, "sites": [[-1, 2], [0, 60], [1, 2]], "radius": "1/2"}
        doc = search.solve(p, bits=48)
        report = checker.verify(p, doc, exact=True)
        require(report["criterion"] == "edge", "expected forced edge")
        print("edge tables", compare(p, doc, report))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--solver")
    parser.add_argument("--finite", action="store_true")
    args = parser.parse_args()
    if args.finite:
        finite()
    if args.solver:
        solver(args.solver)
    if not args.finite and not args.solver:
        audit()
        if (HERE / "TriangleWalk.lean").is_file():
            audit("TriangleWalk")
