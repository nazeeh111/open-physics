"""Recheck the finite tests, including rejected changes, using rational bounds.

Run without flags to verify the stored study. Use --make DIR to build in
a fresh directory. A later --make there validates and keeps finished cases.
"""

import csv
import io
import json
from argparse import ArgumentParser
from decimal import localcontext
from fractions import Fraction as Q
from pathlib import Path

import check
import example
import support

BASE = Path(__file__).resolve().parent.parent
CASES = ("fixed", "moving")
NAMES = ("original", "lift", "outer", "middle")
need = check.demand


def lower_upper_log(c, a, upper):
    """log(c/sqrt(a)) by the atanh series with a symmetric tail bound."""
    z = (c * c - a) / (c * c + a)
    grid = 1 << 140
    z = Q(-((-z * grid) // 1) if upper else (z * grid) // 1, grid)
    need(abs(z) < Q(1, 20), "study series range")
    v = sum(z**i / i for i in range(1, 24, 2))
    err = abs(z) ** 25 / (25 * (1 - z * z))
    return v + err if upper else v - err


def measure(c, result, unit):
    lo = lower_upper_log(Q(c.lo, support.S), result["multiplier_upper"], False) / unit
    hi = lower_upper_log(Q(c.hi, support.S), result["multiplier_lower"], True) / unit
    need(lo <= hi and hi - lo < Q(1, 10**9), "log precision")
    # The nearest 7-place value has to be valid for the entire enclosure.
    d = 10**7
    value = round(lo * d)
    need(round(hi * d) == value and value >= 0, "ambiguous rounding")
    return f"{value // d}.{value % d:07d}"


def proposed(data, m):
    # This is only for checking the names of the three proposals.
    # All sign, incidence, norm and bias checks apply to the data themselves.
    import solve

    roots, eta = check.instance(data)
    exp = ((1 // eta).bit_length() - 1) // m
    weight = min(Q(1, 2), Q(64, 1 << exp))
    return dict(solve.moved(check.polynomial(roots), eta, 1, weight))


def create(data, m, file):
    import solve

    out, failed = solve.plans(data)
    plans = {name: x[0] for name, x in out.items()}
    negatives = {}
    for name, text in failed.items():
        mark = "negative at x = "
        need(text.startswith(mark), "uncertified rejection")
        negatives[name] = dict(point=text[len(mark) :], response=list(proposed(data, m)[name]))
    solve.write(file, dict(input=data, plans=plans, negative=negatives))


def verify_case(file, m, j, family, data):
    case = check.load(file)
    h = Q(1, 10**j)
    need(set(case) == {"input", "plans", "negative"} and case["input"] == data, "wrong case")
    plans, negative = case["plans"], case["negative"]
    need(set(negative) == ({"outer"} if family == "fixed" else set()), "missing negative test")
    need(set(plans) == set(NAMES) - set(negative), "missing plan")
    tests = proposed(data, m)
    C = support.constants(m)["C"]
    numbers = {}
    unit = h if family == "fixed" else h * h
    scores = {}
    for name in NAMES:
        if name in negative:
            obj = negative[name]
            x = check.rational(obj["point"])
            q = tuple(map(check.rational, obj["response"]))
            need(q == tests[name] and abs(x) <= 1, "wrong rejection test")
            need(sum(c * x**i for i, c in enumerate(q)) < 0, "missing sign violation")
            numbers[name] = "negative"
        else:
            plan = plans[name]
            result = check.verify(data, plan)
            if name == "original":
                need(plan["kind"] == "exact", "wrong reference")
            else:
                need(
                    plan["kind"] == "changed"
                    and tuple(map(check.rational, plan["response"])) == tests[name],
                    "wrong proposal",
                )
            numbers[name] = measure(C, result, unit)
            scores[name] = result
    best = min(scores, key=lambda key: scores[key]["multiplier_upper"])
    high = scores[best]["multiplier_upper"]
    need(
        all(name == best or high < r["multiplier_lower"] for name, r in scores.items()),
        "ranking unresolved",
    )
    return [2 * (m + 1), family, j, str(data["tolerance"]), *(numbers[n] for n in NAMES), best]


def suite(folder, make):
    if make:
        folder.mkdir(exist_ok=True, parents=True)
    rows = []
    for m in (2, 3):
        for case in CASES:
            for j in (2, 3, 4, 6):
                file = folder / f"degree-{2 * (m + 1)}-{case}-{j}.json"
                with localcontext() as ctx:
                    ctx.prec = 48
                    data = example.target(m, case, Q(1, 10**j))
                if make and not file.exists():
                    create(data, m, file)
                row = verify_case(file, m, j, case, data)
                rows.append(row)
                print(*row, flush=True)
                if j == 4 and case == "moving":
                    sample = folder / f"input-{2 * (m + 1)}.json"
                    if make and not sample.exists():
                        with sample.open("x", encoding="utf8") as out:
                            out.write(json.dumps(data, indent=2) + "\n")
                    need(check.load(sample) == data, "sample input")
    csvtext = io.StringIO()
    out = csv.writer(csvtext, lineterminator="\n")
    out.writerow(["degree", "family", "minus_log10_h", "tolerance", *NAMES, "best"])
    out.writerows(rows)
    summary = folder / "study.csv"
    if make and not summary.exists():
        with summary.open("x", encoding="utf8") as dest:
            dest.write(csvtext.getvalue())
    need(summary.read_text(encoding="utf8") == csvtext.getvalue(), "summary differs")

    # In the source archive TeX lives one directory above anc/.
    source = BASE / "two.tex"
    if not source.is_file():
        source = BASE.parent / "two.tex"
    if source.is_file():
        import re

        printed = [
            line
            for line in source.read_text(encoding="utf8").splitlines()
            if re.match(r"^[68] & (?:Fixed|Moving)", line)
        ]
        expected = []
        for degree, family, j, _, *rest in rows:
            if j in (2, 6):
                fields = [str(degree), family.title(), "$10^{-" + str(j) + "}$"]
                fields += ["---" if t == "negative" else t for t in rest[:-1]]
                expected.append(fields)
        need(
            [[s.strip() for s in line.rstrip("\\").split("&")] for line in printed] == expected,
            "printed experiment table differs",
        )
        print("All eight printed rows match the enclosures.")
    print("Verified 16 inputs, 56 plans, 168 pairings and 8 negative witnesses.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--make", type=Path, metavar="DIR")
    opts = parser.parse_args()
    suite(opts.make or BASE / "cases", opts.make is not None)
