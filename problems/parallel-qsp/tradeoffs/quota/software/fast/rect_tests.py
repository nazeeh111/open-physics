"""Exact checks of the reductions, rectangle bounds and proof format."""

from collections import Counter
from copy import deepcopy
from itertools import combinations
from math import prod
from random import Random

from rect_check import leaves, read, verify
from rect_math import SQUARE, Domain, ascending, mass, need, quarters, rows
from rect_search import solve
from rect_study import CASES, HERE


def weighted(g):
    total = groups = 0
    for n in range(2, 9):
        m = n // 2
        selections = [sum(1 << j for j in v) for v in combinations(range(n), m)]
        for _ in range(6):
            a = [g.randrange(1, 12) for _ in range(n)]
            b = [g.randrange(1, 12) for _ in range(n)]
            terms = [g.randrange(-5, 6) for _ in range(n)]
            u = [prod(a[i] if mask >> i & 1 else b[i] for i in range(n)) for mask in selections]
            v = [prod(b[i] if mask >> i & 1 else a[i] for i in range(n)) for mask in selections]
            t = [sum(terms[i] for i in range(n) if mask >> i & 1) for mask in selections]
            levels = {j: [] for j in range(1, m + 1)}
            H = max(prod(a), prod(b))
            answer = H
            for group in range(1, 1 << n):
                cap = group.bit_count() // 2
                c = [(group & s).bit_count() for s in selections]
                if group.bit_count() % 2 and cap < m:
                    levels[cap + 1].append(
                        (
                            min(x for x, r in zip(u, c, strict=True) if r <= cap),
                            min(x for x, r in zip(t, c, strict=True) if r <= cap),
                        )
                    )
                    groups += 1
                for d in range(min(c), max(c)):
                    price = min(x if r <= d else y for x, y, r in zip(u, v, c, strict=True))
                    answer = max(answer, price)
            seq = dict(rows(ascending(a, b), [1] * n, m))
            add = dict(rows(sorted(range(n), key=terms.__getitem__), [1] * n, m))
            price = H
            for j, choices in levels.items():
                val1 = mass(a, seq[j]) * mass(b, [1 - x for x in seq[j]])
                val2 = sum(x * y for x, y in zip(add[j], terms, strict=True))
                need(val1 == max(x for x, y in choices), "multiplicative prefix")
                need(val2 == max(y for x, y in choices), "additive prefix")
                price = max(price, val1)
            for _, r in rows(ascending(b, a), [1] * n, m):
                price = max(price, mass(b, r) * mass(a, [1 - x for x in r]))
            need(price == answer, "reversed pair reduction")
            total += 1
    print(total, "weighted tests and", groups, "labeled odd groups")


def repeated(g):
    for _ in range(90):
        k = g.randrange(1, 7)
        counts = [g.randrange(50, 130) for _ in range(k)]
        m = sum(counts) // 2
        weights = [g.randrange(-10, 11) for _ in range(k)]
        order = sorted(range(k), key=weights.__getitem__)
        entries = sorted(w for w, c in zip(weights, counts, strict=True) for _ in range(c))
        costs = [
            sum(entries[: j - 1]) + sum(entries[2 * j - 1 : m + j]) for j in range(1, m + 1)
        ]
        blocked = {
            j: sum(t * u for t, u in zip(row, weights, strict=True))
            for j, row in rows(order, counts, m)
        }
        need(
            all(v == costs[j - 1] for j, v in blocked.items())
            and max(costs) == max(blocked.values()),
            "run boundary",
        )
    print("90 compressed-rank comparisons")


def boxes(g):
    counts = Counter()
    for name in CASES:
        if name == "three-site":
            continue
        D = Domain(read(HERE / "cases" / (name + ".json")))
        for _ in range(20):
            box = SQUARE
            for _j in range(g.randrange(1, 8)):
                box = g.choice(quarters(box))
            a, b, c, e, d = box
            cap, method = D.upper(box, 0, explain=True)
            counts[method] += 1
            for xx in (2 * a, a + b, 2 * b):
                for yy in (2 * c, c + e, 2 * e):
                    x, y = D.values(xx, 2 * d), D.values(yy, 2 * d)
                    value = max(t for t, _, _ in D.candidates(x, y))
                    if cap:
                        need(value <= cap * (2 * d) ** (2 * D.n), "sample above square bound")
                    else:
                        need(
                            value**D.n
                            <= mass(x, D.counts) ** D.m * mass(y, D.counts) ** (D.n - D.m),
                            "centered estimate",
                        )
    print("180 rectangles and 1,620 location pairs", sorted(counts.items()))


def damaged(doc, proof, change):
    q = deepcopy(proof)
    change(q)
    try:
        verify(doc, q)
    except ValueError:
        return
    raise ArithmeticError("damaged evidence accepted")


def protocol():
    folder = HERE / "cases"
    doc = read(folder / "odd-gap.json")
    p = read(folder / "odd-gap.proof.json")
    before = verify(doc, p)
    need(before["decision"] == "strict" and before["complete"], "saved proof")
    for change in [
        lambda q: q.update(bits=True),
        lambda q: q.update(input="another input"),
        lambda q: q.update(complete=True),
        lambda q: q.update(peak=2),
        lambda q: q.update(peak="-1"),
        lambda q: q.update(plane=q["plane"] + "."),
        lambda q: q.update(line=q["line"][:-1]),
        lambda q: q.update(plane="!"),
        lambda q: q["probe"].__setitem__(0, -1),
        lambda q: q["probe"].__setitem__(2, []),
        lambda q: q["probe"][2].append(q["probe"][2][0]),
        lambda q: q["probe"][2].__setitem__(0, 999),
    ]:
        damaged(doc, p, change)
    need(not verify(doc, p | {"plane": "."})["accurate"], "root box should be loose")
    partial = None
    old = None
    for budget in (0, 3, 9, 12, 24, 1000):
        partial = solve(doc, 12, budget, partial)
        ok = verify(doc, partial)
        if old:
            need(
                old["lower"] <= ok["lower"] <= ok["upper"] <= old["upper"], "resume regression"
            )
        old = ok
    need(old["complete"], "resumption did not finish")
    need(sum(1 for _ in leaves(partial["plane"], False)) == old["squares"], "tree count")
    print("12 malformed records rejected, loose record recognized, six resume checks")


if __name__ == "__main__":
    rng = Random(214)
    weighted(rng)
    repeated(rng)
    boxes(rng)
    protocol()
