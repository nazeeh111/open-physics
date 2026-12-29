"""Regression checks for comparison files, rational products and near ties."""

import subprocess
import sys
from copy import deepcopy
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from pathlib import Path
from tempfile import NamedTemporaryFile

from cluster_check import (
    Input,
    Logs,
    dump,
    load,
    peak,
    require,
    same_product,
    unit_product,
    verify,
)
from cluster_solve import solve, stationary
from cluster_study import bernstein

HERE = Path(__file__).resolve().parent
CASES = HERE.parent / "cases"


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ArithmeticError("validation accepted invalid data")


def plans_api():
    p = load(CASES / "outside.json")
    empty = solve(p, True, {})
    verify(p, empty, True, {})
    verify(p, empty, True)
    good = {"trial": [[1, 1, 0, 0], [0, 0, 1, 1]]}
    result = solve(p, True, good)
    verify(p, result, True, good)
    verify(p, result, True)
    reject(verify, p, result, True, {})
    changed = {"trial": list(reversed(good["trial"]))}
    reject(verify, p, result, True, changed)
    reject(verify, p, empty, True, good)
    bad = [None, False, 0, [], ["trial"], "null"]
    bad += [{name: good["trial"]} for name in ("", " ", "cyclic", "rebalanced", "#4")]
    bad += [
        {"trial": x}
        for x in (
            None,
            [],
            [[1, 1, 0, 0]],
            [[1, 1], [0, 0]],
            [[1, 0, 0, 0], [0, 0, 1, 1]],
            [[1, 1, 0, 0], [1, 1, 0, 0]],
            [[True, 1, 0, 0], [0, 0, 1, 1]],
            [[1.0, 1, 0, 0], [0, 0, 1, 1]],
        )
    ]
    for item in bad:
        reject(solve, p, True, item)
        reject(verify, p, result, True, item)
    print("Invalid comparison objects rejected in both APIs", len(bad))


def plans_cli():
    """Exercise the actual command-line paths, including explicit JSON null."""

    def run(program, *args, failure=None):
        r = subprocess.run(
            [sys.executable, "-BSO", HERE / program, *args], text=True, capture_output=True
        )
        if failure is None:
            require(r.returncode == 0, r.stderr)
        else:
            require(
                r.returncode != 0 and failure in r.stderr,
                "unexpected CLI response " + r.stderr,
            )

    source = CASES / "tree.json"
    proof = CASES / "tree.proof.json"
    plans = CASES / "tree.plans.json"
    with NamedTemporaryFile("w", suffix=".json", delete_on_close=False) as f:
        f.write("null\n")
        f.close()
        file = Path(f.name)
        output = file.with_suffix(".proof.json")
        require(not output.exists(), "unexpected preexisting test output")
        try:
            err = "comparison plans must be a JSON object"
            run("cluster_solve.py", source, output, "--plans", file, failure=err)
            require(not output.exists(), "invalid input produced a certificate")
            run(
                "cluster_check.py",
                source,
                proof,
                "--plans",
                file,
                "--require-exact",
                failure=err,
            )
            run("cluster_solve.py", source, output, "--plans", plans, "--search")
            require(
                output.read_bytes() == proof.read_bytes(), "changed output on original plans"
            )
            run("cluster_check.py", source, output, "--plans", plans, "--require-exact")
            altered = deepcopy(load(plans))
            altered["shift1"] = altered["shift2"]
            file.write_text(dump(altered))
            run(
                "cluster_check.py",
                source,
                output,
                "--plans",
                file,
                "--require-exact",
                failure="changed comparison plan",
            )
            file.write_text('{"repeated":[],"repeated":[]}')
            reject(load, file)
        finally:
            output.unlink(missing_ok=True)
    print(
        "Both commands rejected null and accepted the original plans. Changed binding rejected."
    )


def rational_products():
    bases = (2, 3, 4, 6, 9, 12)
    tested = 0
    for powers in product(range(-2, 3), repeat=len(bases)):
        terms = dict(zip(bases, powers))
        numerator = prod(a**e for a, e in terms.items() if e > 0)
        denominator = prod(a ** (-e) for a, e in terms.items() if e < 0)
        require(unit_product(terms) == (numerator == denominator), "wrong rational product")
        tested += 1
    n = 10**150
    require(unit_product({8: n, 2: -3 * n}), "large equal powers")
    require(not unit_product({8: n, 2: 1 - 3 * n}), "large unequal powers")
    require(unit_product({6: n, 10: n, 15: -n, 4: -n}), "mixed powers")
    print("Signed products compared with direct integers", tested, "plus three large cases")


def rational_maxima():
    """Two rational critical points off the lattice and one irrational control."""
    for roots, row, at, expected in [
        ([-1, 1], (1, 2), Q(-1, 3), Q(32, 27)),
        ([-1, "-1/15", 1], (1, 1, 1), Q(5, 9), Q(1568, 3645)),
        ([-1, 0, 1], (1, 1, 1), None, None),
    ]:
        for exponent in (1, 10**20 + 1):
            counts = tuple(m * exponent for m in row)
            p = {
                "k": 2,
                "q": sum(counts),
                "sites": [[x, 2 * m] for x, m in zip(roots, counts)],
            }
            data = Input(p)
            proof = stationary(data, counts)
            _, terms = peak(data, Logs(data.precision), counts, proof)
            if at is None:
                require(terms is None, "irrational extremum called rational")
            else:
                require((at * data.scale).denominator > 1, "expected an off-lattice maximum")
                wanted = {expected.numerator: exponent, expected.denominator: -exponent}
                require(
                    terms is not None and same_product(terms, wanted), "lost rational maximum"
                )
    print("Recovered rational peaks and kept irrational peaks separate at both scales")


def pair(a, b):
    """Sup norm of a quadratic from its endpoints and stationary point."""
    m = (a + b) / 2
    points = [-1, 1] + ([m] if -1 <= m <= 1 else [])
    return max(abs((x - a) * (x - b)) for x in points)


def common_endpoints():
    """Two equal endpoints must suffice, even without a unique maximizer."""
    for m in (Q(3), Q(10**240)):
        sites = (-m, m, -1 / m, 1 / m)
        problem = {"k": 2, "q": 2, "sites": [[str(x), 1] for x in sites]}
        result = verify(problem, solve(problem, True), True)
        require(result["minimum"]["exact_choice"], "unproved common endpoint")
        require(result["minimum"]["dyadic"]["numerators"] == [0, 0], "lost K=1")
        for row in result["chosen"]["rows"]:
            a, b = (x for x, count in zip(sites, row) if count)
            require(
                abs((1 - a) * (1 - b)) == abs((1 + a) * (1 + b)) == pair(a, b) == m - 1 / m,
                "the two endpoints must both maximize each quadratic",
            )
    print("Verified two common endpoint maxima at small and large coordinate heights")


def four_sites():
    z = (Q(-4), Q(-1, 4), Q(-1, 10), Q(1))
    require(bernstein(z, (1, 1, 1, 1)) == (Q(81, 20),) * 2, "full norm")
    count = 0
    for change in (Q(0), Q(1, 10**5), Q(-1, 10**5), Q(1, 10**65), Q(-1, 10**65)):
        for sites in permutations((z[0], z[1] + change, z[2], z[3])):
            values = sorted(
                pair(sites[0], sites[i]) * pair(*[sites[j] for j in range(1, 4) if i != j])
                for i in range(1, 4)
            )
            p = {"k": 2, "q": 2, "sites": [[str(a), 1] for a in sites]}
            result = verify(p, solve(p, True), True)
            minimum = result["minimum"]
            if not change:
                require(values == [Q(33, 4), Q(33, 4), Q(45, 4)], "pairing values")
                require(
                    minimum["proven_within_table"] == minimum["rare_tables"] == 2,
                    "rational tie",
                )
            if not change or abs(change) == Q(1, 10**5):
                rows = result["chosen"]["rows"]
                got = prod(pair(*[x for x, m in zip(sites, row) if m]) for row in rows)
                require(minimum["exact_choice"] and got == values[0], "incorrect pairing")
            else:
                require(values[0] < values[1] and not minimum["exact_choice"], "false tie")
            count += 1
    print("Input orders and perturbations of the four-site tie", count)


if __name__ == "__main__":
    plans_api()
    plans_cli()
    rational_products()
    rational_maxima()
    common_endpoints()
    four_sites()
