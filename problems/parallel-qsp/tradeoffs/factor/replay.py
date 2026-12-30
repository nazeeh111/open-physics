"""Replay the existing study certificates and ideal walk budgets."""

import csv
import json
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import NamedTemporaryFile

import factor

insist = factor.insist
load = factor.check.load

BASE = factor.BASE


def records():
    for folder, method in (("strip", "strip"), ("clusters", "clusters"), ("rates", "three")):
        for p in sorted((BASE / folder / "cases").glob("*.proof.json")):
            yield method, p.with_name(p.name.removesuffix(".proof.json") + ".json"), p
    for p in sorted((BASE / "matching").glob("*/proof.json")):
        yield "matching", p.with_name("input.json"), p
    for p in sorted((BASE / "results").glob("*/*.json")):
        if p.stem in ("exact", "carrier", "mesh"):
            yield "direct" if p.stem == "exact" else p.stem, p.with_name("input.json"), p


def check(method, src, record, *args):
    before = record.read_bytes()
    with redirect_stdout(StringIO()) as out:
        rc = factor.main(
            ["verify", str(src), str(record), "--native", "--backend", method, "--json", *args]
        )
    insist(rc == 0, (method, src, record, rc))
    r = json.loads(out.getvalue())
    insist(
        r["action"] == "Rechecked" and r["backend"] == method and before == record.read_bytes(),
        record,
    )
    return r


def main():
    from menus import cases, menu, selected

    expected = dict(direct=25, carrier=14, mesh=14, strip=15, clusters=11, three=12, matching=7)
    counts = Counter()
    for mode, src, p in records():
        r = check(mode, src, p)
        print(mode, p.relative_to(BASE), r["status"], r["chosen"]["K2"])
        counts[mode] += 1
    insist(counts == expected, counts)
    print("Checked", sum(counts.values()), "native allocations", dict(counts))
    with (BASE / "planning/budgets.csv").open() as f:
        reference = list(csv.DictReader(f))
    studies = cases()
    total = 0
    for name in selected():
        src = BASE / "results" / name / "input.json"
        plan = menu(name, load(BASE / "planning" / (name + ".json")))
        *_, tail = studies[name]
        with NamedTemporaryFile() as f:
            f.write(factor.encode(plan).encode())
            f.flush()
            r = check("plan", src, Path(f.name), "--tail", str(tail))
        cases_ = r["budget"]["reports"]
        expected = [v for v in reference if v["case"] == name]
        insist(len(cases_) == len(expected), name)
        for row in expected:
            obj = cases_[row["method"]]
            for key in ("shots", "depth", "copies", "calls"):
                insist(obj[key] == int(row[key]), (name, row["method"], key))
            insist(
                (r["budget"]["selected"] == row["method"]) == (row["chosen"] == "True"), name
            )
            total += 1
        print("Walk menu", name, "tail", tail, r["budget"]["selected"], len(cases_))
    insist(total == 21, "wrong number of programs")
    print("Checked 21 walk budgets and selection on all seven menus.")


if __name__ == "__main__":
    main()
