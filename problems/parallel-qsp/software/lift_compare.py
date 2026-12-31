"""Rebuild same-input certificates with the general price, count and join programs."""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
from subprocess import run
import sys

from lift_check import need, read, verify


def write_new(path, spec):
    if not path.exists():
        with path.open("x", encoding="utf-8") as f:
            json.dump(spec, f, indent=1)
            f.write("\n")
    need(spec == read(path), "input mismatch")


def coefficients(types):
    ans = [Q(1)]
    for x, h, n in types:
        x, h = Q(x), Q(h)
        for _ in range(n):
            new = [Q(0)]*(len(ans)+2)
            for i, u in enumerate(ans):
                new[i] += u*(x*x+h)
                new[i+1] -= 2*x*u
                new[i+2] += u
            ans = new
    return list(map(str, ans))


def benchmark(root, cases, stage, drift, tasks):
    name = f"heat-7-{drift}"
    out = stage/name
    out.mkdir(exist_ok=True, parents=True)
    base = cases/(name+".json")
    spec = read(base)
    witness = cases/(name+".proof.json")
    report = verify(spec, read(witness), exact=True, require_sector=True)
    print(name, "lift", report["cuts"], "cuts", witness.stat().st_size, "bytes", flush=True)
    price = root/"tradeoffs"/"prices"/"software"
    general = root/"software"
    write_new(out/"sites.json", {"quadratics": spec["types"], "k": 2, "q": 7})
    write_new(out/"counts.json", spec["types"])
    write_new(out/"power.json", coefficients(spec["types"]))

    def execute(cmd):
        p = run([sys.executable, "-BSO", *cmd], cwd=out, text=True, capture_output=True)
        if p.returncode != 0:
            raise ValueError(f"{cmd} failed\n{p.stdout[-450:]}\n{p.stderr[-850:]}")
        return p.stdout

    for task in tasks:
        file = out/(task+".proof.json")
        commands = {
            "join": ([general/"join.py", "power.json", file.name,
                      "--sample", "1024", "--steps", "32"],
                     [general/"join_check.py", file.name, "--input", "power.json"]),
            "price": ([price/"price_solve.py", "sites.json", file.name, "--steps", "20", "--json"],
                      [price/"price_check.py", "sites.json", file.name, "--json"]),
            "count": ([general/"countcuts.py", "counts.json", file.name, "--steps", "4096"],
                      [general/"countcuts_check.py", "counts.json", file.name]),
        }
        produce, check = commands[task]
        if not file.exists():
            execute(produce)
        answer = execute(check)
        if task == "join":
            values = dict(row.split(" ", 1) for row in answer.strip().splitlines())
            lo, hi = map(Q, values["optimal_squared"].split())
            need(lo <= report["lo"] <= hi, "join incompatible with exact cost")
            line = " ".join(answer.splitlines()[:6])
        elif task == "price":
            rec = json.loads(answer)
            line = str({t: rec[t] for t in ("complete", "exact_choice", "pending", "nodes",
                                           "leaves", "cuts", "visited") if t in rec})
        else:
            line = answer.strip()
        print(name, task, file.stat().st_size, "bytes", line, flush=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path, help="parallel-qsp directory")
    p.add_argument("cases", type=Path, help="paired filter directory")
    p.add_argument("output", type=Path, help="directory for the comparison certificates")
    p.add_argument("--methods", choices=("join", "price", "count"), nargs="+",
                   default=["join", "count", "price"])
    a = p.parse_args()
    for drift in (1, 28):
        benchmark(a.root.resolve(), a.cases, a.output, drift, a.methods)
