"""No-assert regressions for beta-filter-1. Run with Python 3.12."""

import csv
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from math import prod
from pathlib import Path

import beta_check as cold
import beta_solve as make

HERE = Path(__file__).resolve().parent
DEFAULT = {"k": 4, "q": 16, "eta": Q(1, 100), "delta": Q(1, 20)}


def test(condition, why):
    if not condition:
        raise ArithmeticError(why)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ArithmeticError("unexpected acceptance by " + fn.__name__)


def damaged():
    example = make.generate(k=4, q=3)
    frozen = deepcopy(example)
    rejected = 0
    changes = (
        ("format", "other"),
        ("request.k", 3),
        ("request.k", False),
        ("request.q", 1),
        ("request.q", 129),
        ("request.delta", [0, 1]),
        ("request.delta", [2, 40]),
        ("request.eta", [1, 0]),
        ("request.eta", [1, 1000]),
        ("request.eta", None),
        ("request.eta", [True, 100]),
        ("request.delta", [1, 1 << 40]),
        ("p", [5, 15]),
        ("p", [2, 3]),
        ("controls.pure_trace", False),
        ("controls.peak_trace.1", [1, 1]),
        ("controls.mixed_trace", [1, 2]),
        ("moment_bits", 64),
        ("moment_bits", 224),
        ("log.bits", 96),
        ("log.floor", example["log"]["floor"] + 1),
        ("plans", None),
        ("plans.paired.pure_second", 1),
        ("plans.paired.rows.0.copies", True),
        ("plans.paired.rows.0.norm2", [2, 1]),
        ("plans.paired.rows.0.powers", [1, 1, 1]),
        ("plans.paired.rows.1.powers", [2, 1, 0]),
        ("plans.paired.A", [1, 1]),
        ("plans.separate.rows.1.copies", 0),
        ("plans.separate.rows.0.powers.0", 5),
        ("plans.separate.rows.0.norm2", [3, 1]),
        ("plans.separate.peak.model", "dust"),
        ("plans.paired.peak.model", "dust"),
        ("plans.separate.mixed_second", [2, 3]),
        ("plans.paired.peak_second_lower", [1, 1]),
        ("plans.separate.peak.bits", 20000),
        ("plans.paired.peak.bits", True),
        ("plans.paired.peak.left", 0),
        ("plans.separate.V", None),
        ("plans.paired.V", [2, 1]),
        ("plans.separate.range_rounds", False),
    )
    for path, replace in changes:
        obj = deepcopy(example)
        parts = path.split(".")
        dst = obj
        for key in parts[:-1]:
            dst = dst[int(key) if key.isdigit() else key]
        key = parts[-1]
        dst[int(key) if key.isdigit() else key] = replace
        reject(cold.verify, obj)
        rejected += 1
    for base in (example, make.generate(q=2)):
        for tag in base["plans"]:
            for d in (-1, 1):
                for key in ("left", "range_rounds", "raw_rounds", "V"):
                    obj = deepcopy(base)
                    row = obj["plans"][tag]
                    if key == "left":
                        row["peak"]["left"] += d
                    elif key == "V":
                        row["V"] = [y + d for y in row["V"]]
                    else:
                        row[key] += d
                    reject(cold.verify, obj)
                    rejected += 1
    for key, wrong in DEFAULT.items():
        reject(cold.verify, make.generate(), {key: wrong + 1})
        rejected += 1
    for raw in (
        b'{"k":4,"k":4}',
        b'{"q":NaN}',
        b'{"q":4.0}',
        b'{"q":Infinity}',
        b"\xff",
        b"1" * 3201,
        b" " * 131073,
    ):
        reject(cold.decode, raw)
        rejected += 1
    reject(cold.verify, cold.decode(b"null"))
    reject(cold.verify, example | {"selected": "paired"})
    reject(cold.verify, example | {"plans": example["plans"] | {"unused": None}})
    reject(cold.stationary, [1, 1, 1], 3, 2, True)
    test(example == frozen, "verifier changed the record")
    print(
        rejected + 4, "invalid or altered records, assumptions and derivative proofs rejected"
    )


def g(row, x):
    i, j, h = row
    return x ** (2 * i + 1) * (1 - x) ** (2 * j) * (1 + x) ** (2 * h)


def peak_checks(sweep):
    count = 0
    for q in range(2, 129) if sweep else (2, 3, 4, 8, 12, 16, 32, 64, 128):
        for tag, arms, _ in make.variants(2, q)[1]:
            rows = [tuple(v // 2 for v in t) for t in arms]
            dust = q == 2 and tag == "paired"
            polynomial, offset = cold.polynomial(rows, q, dust)
            x = make.peak_cell(arms, dust, 20)
            cold.stationary(polynomial, x, 20, dust)
            for t in (Q(1, 2), Q(5, 8), Q(7, 8)):
                arg = t if dust else (2 * t - 1) ** 2
                p = sum(c * arg**j for j, c in enumerate(polynomial)) / (1 << offset)
                expected = (
                    t**5 * (1 - 2 * t**3 + t**5)
                    if dust
                    else prod(g(row, t) + g(row, 1 - t) for row in rows)
                )
                test(p == expected, ("power sums", q, tag, t))
            count += 1
    print(count, "global derivative checks and", 3 * count, "exact scalar evaluations")


def actual_moment(record, name, groups):
    """Evaluate a block spectrum given as (multiplicity,eigenvalue)."""
    k = record["request"]["k"]
    p = Q(*record["p"])
    plan = record["plans"][name]
    A = Q(*plan["A"])
    test(sum(n * t for n, t in groups) == 1, "trace")
    norms = [Q(*row["norm2"]) for row in plan["rows"]]
    w = [row["powers"] for row in plan["rows"]]
    factors = [sum(n * g(arm, t) for n, t in groups) for arm in w]
    value = A * A * prod(m / n for m, n in zip(factors, norms)) ** (k // 2)
    test(value == A * prod(factors) ** (k // 2) / p**k, "normalization")
    return value


def spectra():
    trials = 0
    for q in (2, 3, 4, 16):
        r = make.generate(q=q)
        for row in cold.verify(r):
            name = row["plan"]
            lv, hv = row["V"]
            pure = [(1, Q(1))]
            mixed = [(2, Q(1, 2))]
            test(actual_moment(r, name, pure) == 0, "pure")
            test(actual_moment(r, name, mixed) == row["mixed_second"][0], "mixed")
            for s in (
                [(3, Q(1, 3))],
                [(1, Q(2, 3)), (2, Q(1, 6))],
                [(1, Q(9, 10)), (5, Q(1, 50))],
                [(3, Q(0)), (4, Q(1, 4))],
            ):
                test(0 <= actual_moment(r, name, s) <= hv, "multilevel spectrum")
                trials += 1
            x = row["x"][0]
            rank_two = actual_moment(r, name, [(1, x), (1, 1 - x)])
            if name == "paired" and q == 2:
                # One eigenvalue x and n equal residual eigenvalues.
                # A finite witness above the certified lower endpoint
                # illustrates why the binary reduction would be wrong.
                n = 1 << 180
                tiny = actual_moment(r, name, [(1, x), (n, (1 - x) / n)])
                test(rank_two < lv <= tiny < hv, "exceptional spectrum")
                obj = deepcopy(r)
                obj["plans"][name]["peak"]["model"] = "binary"
                reject(cold.verify, obj)
            else:
                test(lv <= rank_two <= hv, "witness")
    print(trials, "finite multi-level spectra and all pure, mixed and peak controls passed")


def asymptotic_bounds(rows):
    """Test both one-sided correction estimates with rational arithmetic."""
    s, b = rows
    k, q = b["k"], b["q"]
    if q < 6:
        return
    m = 2 * q - 5
    limit = min(Q(1, 3), Q(5, q)) ** m
    # z=(v-1)/(v+1) and positive log tails.
    lo, hi = (v / (2**k) for v in b["V"])
    test(1 < lo < hi < 2, "log expansion range")
    l, h = ((v - 1) / (v + 1) for v in (lo, hi))
    first = Q(3, 8 * q * q)
    test(2 * (l + l**3 / 3) / k > first, "leading correction")
    test(
        2 * (h + h**3 / (3 * (1 - h * h))) / k < first + Q(2, 3 * q * q * (q - 2)) + limit,
        "explicit remainder",
    )

    # Direct subtraction of the two rounded moments can lose every
    # significant digit. Compare their pointwise ratio at the two
    # optimal cells instead, using a positive factored expression.
    def interval(x):
        l, h = x
        a, b = (1 - h) / h, (1 - l) / l
        den = 1 << 64
        a, b = Q((a * den) // 1, den), Q(-((-b * den) // 1), den)
        u, v = (1 + 2 * a) / (2 + a), (1 + 2 * b) / (2 + b)
        low = (
            a**m
            * (1 - b**4)
            * (u * u - b * b)
            / ((1 + b ** (m + 2)) * (1 + b ** (m + 4) * v * v))
        )
        high = (
            b**m
            * (1 - a**4)
            * (v * v - a * a)
            / ((1 + a ** (m + 2)) * (1 + a ** (m + 4) * u * u))
        )
        return low, high

    lower = interval(s["x"])[0]
    upper = interval(b["x"])[1]
    test(0 < lower <= upper < 2 * limit, "relative difference")
    if q == 128:
        scale = 4 * (2 * q) ** m
        test(
            Q(8, 5) < scale * lower / (1 + lower) < scale * upper < Q(17, 10),
            "scaled correction",
        )


def standard():
    rows = []
    cases = HERE.parent / "cases"
    filenames = sorted(cases.glob("*.json"))
    test(len(filenames) == 13, "case count")
    for path in filenames:
        record = cold.read(path)
        k, q = int(path.stem[1:3]), int(path.stem[5:8])
        pair = cold.verify(record, DEFAULT | {"k": k, "q": q})
        asymptotic_bounds(pair)
        test(pair[0]["V"][0] > pair[1]["V"][1], "raw comparison")
        for row in pair:
            test(row["range_rounds"] > row["raw_rounds"], "bound order")
            for key in ("x", "A", "K4", "V", "peak_trace", "mixed_trace", "mixed_second"):
                lo, hi = map(Q, cold.display(row[key], 13))
                test(lo <= row[key][0] <= row[key][1] <= hi, ("CSV rounding", k, q, key))
        if (k, q) == (4, 16):
            expected = [(47952481125737384419328, 52383689825805), (24663927, 1188015)]
            test(
                [(r["range_rounds"], r["raw_rounds"]) for r in pair] == expected,
                "reference rounds",
            )
            test(
                make.serialize(make.generate()) == path.read_text(encoding="utf-8"),
                "deterministic generation",
            )
            test(pair[0]["peak_trace"][0] == Q(225, 256), "large-state target")
        rows.extend(pair)
    saved = (cases / "results.csv").read_bytes()
    test(saved == cold.table(rows).encode("ascii"), "whole table")
    entries = list(csv.DictReader(saved.decode("ascii").splitlines()))
    test(len(entries) == 26, "CSV cardinality")
    print(len(entries), "complete CSV rows independently replayed")


def histogram():
    doc = make.generate()
    for mode in ("paired", "separate"):
        n = doc["plans"][mode]["raw_rounds"]
        test(cold.estimate(doc, mode, 0, 0) == 0, "all failures")
        test(cold.estimate(doc, mode, 15, 15) == 0, "sign cancellation")
        y = cold.estimate(doc, mode, n, 0)
        test(0 < y < Q(*doc["plans"][mode]["A"]), "shrinkage")
        z = cold.estimate(doc, mode, 5, 9)
        test(z == -4 * y / n, "histogram linearity")
        lo, hi = map(Q, cold.display((z, z)))
        test(lo <= z <= hi < 0, "negative display")
        for a, b in ((-1, 0), (0, True), (n, 1), (n + 1, 0)):
            reject(cold.estimate, doc, mode, a, b)
    reject(cold.estimate, doc, "wrong", 0, 0)
    print("Both signed histogram estimators passed.")


def options():
    for opts in (
        {"k": 1},
        {"k": 3},
        {"k": 34},
        {"q": 0},
        {"q": True},
        {"q": 129},
        {"q": 128, "k": 6},
        {"eta": Q(0)},
        {"delta": Q(1)},
        {"eta": Q(1, 1 << 32)},
    ):
        try:
            make.generate(**opts)
        except ValueError:
            continue
        raise ArithmeticError(("bad request", opts))
    for arg in ("0", "-.1", "1/0", "1e1000000", "1.57", "a/b"):
        reject(make.unit, arg)
    for eta, delta in (
        (Q(1, 100), Q(1, 16)),
        (Q(1, 2**31 - 1), Q(1, 2**31 - 3)),
        (Q(7, 911), Q(9, 200)),
    ):
        settings = DEFAULT | {"q": 5, "k": 6, "eta": eta, "delta": delta}
        cold.verify(make.generate(**settings), settings)
    print("Bounds and non-default rational requests passed")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument(
        "--sweep",
        action="store_true",
        help="check both univariate models for every q from 2 through 128",
    )
    args = cli.parse_args()
    standard()
    histogram()
    options()
    damaged()
    spectra()
    peak_checks(args.sweep)
    print("All filter checks passed.")


if __name__ == "__main__":
    main()
