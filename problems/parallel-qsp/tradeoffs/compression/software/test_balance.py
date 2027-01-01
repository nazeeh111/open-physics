"""Exact scalar enumeration, continuous benchmark cases and negative tests."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import prod
from pathlib import Path

from balance import allocate, solve, parse
from check_balance import check, load, verify


ROOT = Path(__file__).resolve().parents[1] / "cases"


def scalar_cases():
    """Test the row algorithm on small integral instances without rounding."""
    instances = matches = 0
    for n in range(2, 13):
        for k in range(2, n + 1):
            if n % k:
                continue
            q = n // k
            ratio = max(
                F(4 * a * n * (k - a) ** 2, k**3 * (n - a)) for a in range(1, k // 2 + 1)
            )
            exact = False
            for raw in combinations_with_replacement(range(4, -1, -1), n):
                groups = [0] * k
                for row in range(0, n, k):
                    order = sorted(range(k), key=groups.__getitem__)
                    for j, x in zip(order, raw[row : row + k]):
                        groups[j] += x
                a = sum(raw)
                b = n * sum(x * x for x in raw) - a * a
                c = sum(abs(k * y - a) for y in groups)
                lhs = n * c * c * ratio.denominator
                rhs = k**3 * b * ratio.numerator
                check(lhs <= rhs, "scalar theorem")
                if lhs == rhs and lhs:
                    exact = True
                    matches += 1
                instances += 1
            check(exact, (k, q, "sharpness"))
    print("Scalar lists", instances, "nonconstant equalities", matches)


def partitions(items, q):
    if not items:
        yield ()
    else:
        for rest in combinations(items[1:], q - 1):
            block = (items[0], *rest)
            unused = tuple(i for i in items if i not in block)
            for others in partitions(unused, q):
                yield (block, *others)


def compare(data, answer):
    """Exact optimum when the endpoint lower bound of one is attained."""
    k, z, counts = parse(data)
    check(all(t == 1 for t in counts), "labeled occurrences")
    n, q = len(z), len(z) // k
    # Every log modulus is concave here.
    check(all(abs(a) > 1 and (abs(a) - 1) ** 2 >= b for a, b in z), "concavity")
    side = {}

    def classify(group):
        def derivative(x):
            return sum((x - z[i][0]) / ((x - z[i][0]) ** 2 + z[i][1]) for i in group)

        # -1 means the left endpoint, +1 means the right.
        return -1 if derivative(-1) <= 0 else 1 if derivative(1) >= 0 else 0

    def squared(group, x):
        return prod((x - z[i][0]) ** 2 + z[i][1] for i in group)

    for group in combinations(range(n), q):
        side[group] = classify(group)
    check(classify(range(n)) == -1, "full maximum")
    successes = tried = 0
    for partition in partitions(tuple(range(n)), q):
        tried += 1
        if all(side[group] == -1 for group in partition):
            successes += 1
    check(successes > 0, "no exact optimum")

    def value(blocks):
        for block in blocks:
            check(side[block] != 0, "interior maximum")
        return prod(squared(g, side[g]) / squared(g, -1) for g in blocks)

    first = tuple(tuple(range(i, i + q)) for i in range(0, n, q))
    chosen = tuple(tuple(i for i, m in enumerate(row) if m) for row in answer["allocation"])
    return tried, successes, value(first), value(chosen)


def reject(data, report):
    rejected = 0
    for path, value in (
        (("q",), 3),
        (("k",), True),
        (("log_bits",), 14),
        (("log_cost", 1), 0),
        (("allocation", 0, 0), -1),
        (("allocation", 1, 1), False),
        (("allocation", 0), report["allocation"][2]),
        (("norms", 0, "at"), "0"),
        (("norms", 0, "depths"), [1]),
        (("norms", 1, "bounds"), [0, 1]),
        (("norms", 1, "bounds"), [10**30, 10**30]),
        (("norms", 2, "depths", 0), 0),
        (("norm_indices", 0), 1),
        (("extra",), 0),
    ):
        edited = deepcopy(report)
        parent = edited
        for key in path[:-1]:
            parent = parent[key]
        parent[path[-1]] = value
        try:
            verify(data, edited)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError(("accepted corruption", path))
    return rejected


def main():
    scalar_cases()
    for key in ("slopes", "contrast", "large"):
        obj = load(ROOT / (key + ".json"))
        answer = load(ROOT / (key + "-proof.json"))
        check(solve(obj) == answer, "nonreproducible certificate")
        print(key, "log cost numerators and bits", verify(obj, answer))
        if key == "slopes":
            print("Rejected corruptions", reject(obj, answer))
        if key != "large":
            tried, exact, baseline, chosen = compare(obj, answer)
            print("Unlabeled partitions of occurrences", tried, "unit optima", exact)
            print("Squared costs in input order and sorted rows", baseline, chosen)
            check((chosen == 1) == (key == "slopes"), "unexpected equality")
        else:
            # Convexity of log norm in a two-location count is a
            # separate optimality certificate for this allocation.
            loads = [r[0] for r in answer["allocation"]]
            check(max(loads) - min(loads) <= 1, "unbalanced two-location input")
    # Include an exact real root at the center, imaginary ties and a
    # case with all three initial witness positions at real roots.
    for data in (
        {"k": 2, "roots": [[0, 0, 1], [0, 512, 1], [59, 1, 1], [-38, 2, 1]]},
        {"k": 2, "roots": [[-1, 0, 1], [0, 0, 2], [1, 0, 1]]},
        {"k": 3, "roots": [[2, 1, 1], [3, 5, 1], [58, 123, 1]]},
    ):
        verify(data, solve(data))
    try:
        solve(load(ROOT / "slopes.json"), limit=1)
    except ValueError:
        pass
    else:
        raise RuntimeError("unresolved cover accepted")
    print("Mixed cases 3, unresolved covers rejected 1")


if __name__ == "__main__":
    main()
