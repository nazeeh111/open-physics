"""Independent comparisons with previously published assignment routes.

Requires the full parallel-qsp checkout for packet proof replay. The angle
and moment proposals are optional and use the sibling NumPy installation.
These are benchmark utilities only, not imports of factor.py or its verifier.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
from subprocess import run
from sys import executable

import factor  # Registers the sibling solvers before their imports.

# isort: split
from chord import Chord
from polish_cases import cases
from polish_check import total, unit
from polish_study import cli, require, table
from row_model import Model, pack
from trials import logarithmic


def price(data, entries):
    """Check all rows of all proposals at the *input* root coordinates."""
    pool = factor.inventory(data)
    model = Model(data, pool, 48)
    oracle = Chord(model.z, sum(model.m), model.b)
    norms = {model.m: oracle.row(model.m)}
    a, b = norms[model.m][:2]
    for method, plan in entries.items():
        model.check(pack(plan))
        for row in plan:
            if row not in norms:
                norms[row] = oracle.row(row)
        l, h = total(plan, norms)
        interval = [0, 0] if unit(model, plan, norms) else [max(0, l - b), h - a]
        raw = {
            "log_full": [a, b],
            "log_K": {
                "denominator_power": model.b,
                "chosen": interval,
                "minimum": [0, interval[1]],
            },
            "rows": [
                {"times": t, "counts": list(row), "log_norm": list(norms[row][:2])}
                for row, t in plan.items()
            ],
            "criterion": "feasible",
            "complete": False,
            "exact_choice": False,
        }
        cost = logarithmic(raw, model.k, (F(1, 40), F(1, 20), F(0)), 48)["chosen"]["K"]
        yield method, cost


def assign_baselines(data):
    """Run the existing angular and indexed proposals, without new root finding."""
    import angles
    import assign

    sites = list(factor.inventory(data))
    require(len(sites) == data["k"] * data["q"], "one occurrence per site expected")
    # Real and imaginary approximations are for proposal generation only.
    points = [(x, F(sqrt(float(h))), F(0)) for x, h in sites]
    indexed = angles.proposals(angles.angle_proxies(points, data["k"]), data["k"], len(sites))
    indexed.update(assign.proposals(points, data["k"], data["q"]))
    plans = {}
    for name, groups in indexed.items():
        require(
            sorted(i for g in groups for i in g) == list(range(len(sites))),
            "incomplete indexed assignment",
        )
        plans[name] = Counter(tuple(int(i in g) for i in range(len(sites))) for g in groups)
    yield from price(data, plans)


def packet_optimum(data, project, rows):
    """Run the sibling independent verifier in an isolated module namespace."""
    program = """
from packet_planes_check import verify
from verify import read
import json, sys
record=read(sys.argv[1])
data=json.load(sys.stdin)
spec=dict(types=data["quadratics"], k=data["k"])
if data["q"]*data["k"] != sum(x[-1] for x in spec["types"]):
    raise ValueError("different cap")
print(json.dumps(verify(spec,record,exact=True)))
"""
    path = project / "packets/lines/cloud-5.json"
    proc = run(
        [executable, "-BSO", "-c", program, str(path.resolve())],
        input=factor.encode(data).encode(),
        cwd=project / "software",
        capture_output=True,
        check=False,
    )
    require(proc.returncode == 0, "packet checker failed: " + proc.stderr.decode()[-800:])
    bound = factor.decode(proc.stdout)
    require(bound["exact_choice"], "a group-total bound alone is insufficient")
    counts = factor.decode(path.read_bytes())["row"]
    require(
        any(row["counts"] == counts for row in rows),
        "polish table differs from certified packet optimum",
    )
    return bound["K"]


def compare(root, project, indexed):
    result = []

    def note(name, method, pair):
        result.append({"case": name, "method": method, "K_lo": pair[0], "K_hi": pair[1]})
        print(name, method, *pair, flush=True)

    for name, data in cases():
        if name not in ("five", "mixed32", "wave", "cloud"):
            continue
        inp, proof = root / (name + ".json"), root / (name + ".proof.json")
        require(factor.decode(inp.read_bytes()) == data, "different benchmark input")
        report = cli("verify", inp, proof, "--backend", "polish")[0]
        note(name, "polish", report["chosen"]["K"])
        note(name, "cyclic", report["comparison"]["chosen"]["K"])
        if name == "five":
            old = cli(
                "verify",
                factor.HERE / "examples/window.json",
                factor.HERE / "cases/five.json",
                "--exact",
            )[0]
            require(
                factor.decode((factor.HERE / "examples/window.json").read_bytes()) == data,
                "five-site input mismatch",
            )
            rows = lambda doc: {tuple(u["counts"]): u["times"] for u in doc["rows"]}
            require(rows(report) == rows(old), "different counts from exact row optimum")
            note(name, "rows-optimum", old["chosen"]["K"])
        elif name == "cloud":
            optimum = packet_optimum(data, project, report["rows"])
            note(name, "packet-optimum", optimum)
            require(
                F(report["chosen"]["K"][0]) >= F(optimum[0])
                and F(report["chosen"]["K"][1]) <= F("1.001") * F(optimum[0]),
                "cloud optimum comparison",
            )
        elif indexed:
            for method, pair in assign_baselines(data):
                note(name, method, pair)
    return table(result)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=factor.HERE / "polish")
    ap.add_argument("--project", type=Path, default=factor.BASE.parent)
    ap.add_argument("--indexed", action="store_true", help="also run the NumPy proposals")
    ap.add_argument("--csv", type=Path, help="new output file")
    args = ap.parse_args()
    data = compare(args.root, args.project, args.indexed)
    if args.csv:
        with args.csv.open("xb") as handle:
            handle.write(data)
