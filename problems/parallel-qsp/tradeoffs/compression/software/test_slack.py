"""Integer checks for capped subsets and a certified two-location example."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

from slack import solve, subset, verify
from check_balance import check, load


def scalar():
    cases = equalities = 0
    for n in range(2, 10):
        for values in combinations_with_replacement(range(-2, 3), n):
            sx = sum(values)
            variance = sum((n * x - sx) ** 2 for x in values)
            for m in range(1, n // 2 + 1):
                g = subset(values, m)
                check(len(set(g)) == len(g) and m <= len(g) <= n - m, "subset size")
                ds = sum(n * values[j] - sx for j in g)
                check(n * (n - 1) * ds**2 <= m * m * variance, "deviation")
                cases += 1
                if variance and n * (n - 1) * ds**2 == m * m * variance:
                    equalities += 1
    print("Capped scalar lists", cases, "nonconstant equalities", equalities)


def main():
    scalar()
    folder = Path(__file__).resolve().parents[1] / "cases"
    data = load(folder / "slack.json")
    proof = load(folder / "slack-proof.json")
    check(solve(data, 6) == proof, "capped certificate")
    print("Capped example", verify(data, 6, proof))
    # The unmarked factor has d copies of 447 and maximal value 448**d.
    # As d increases the marked factor's loss relative to the full product
    # is governed pointwise by (448/(447-x))**d, a nondecreasing function.
    # Thus the smallest feasible d=2 is optimal.
    check(proof["allocation"] == [[1, 5], [0, 2]], "wrong allocation")
    check(F(1, 64) == 7 * F(1, 448), "centered first-order slopes")
    check(F(1, 64)**2 + 7 * F(1, 448)**2 < F(1, 169), "budget")
    bad = 0
    for cap, path, val in (
        (5, ("cap",), 5),
        (6, ("allocation", 0, 1), 6),
        (6, ("norms", 0, "at"), "0"),
        (6, ("log_cost", 0), 0),
        (6, ("norms", 2, "bounds"), [0, 1]),
    ):
        modified = deepcopy(proof)
        p = modified
        for z in path[:-1]:
            p = p[z]
        p[path[-1]] = val
        try:
            verify(data, cap, modified)
        except ValueError:
            bad += 1
        else:
            raise RuntimeError(("accepted invalid certificate", path))
    for n in (3, 5, 10, 17, 64):
        for m in sorted(set((1, n // 3, n // 2))):
            values = [F(x**3 - 170, x + 3) for x in range(n)]
            subset(values, m)
    odd = {"k": 2, "roots": [[-45, "3/5", 5], [777, 7, 6]]}
    verify(odd, 8, solve(odd, 8))
    print("Rejected changes", bad, "and verified odd input")
    check(solve(data, 6, window=True) == proof, "fallback")
    data = load(folder / "window.json")
    proof = load(folder / "window-proof.json")
    check(solve(data, 32767, window=True) == proof, "window case")
    check(proof["allocation"] == [[1, 1], [16383, 16383]], "window counts")
    print("Window case", verify(data, 32767, proof))
    damaged = deepcopy(proof)
    damaged["allocation"].reverse()
    damaged["norms"][1], damaged["norms"][2] = damaged["norms"][2], damaged["norms"][1]
    try:
        verify(data, 32767, damaged)
    except ValueError as exc:
        check(str(exc) in ("selected mass", "selected size"), "unexpected rejection")
    else:
        raise RuntimeError("window size test failed")
    print("Rejected complementary window")


if __name__ == "__main__":
    main()
