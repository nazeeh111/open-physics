"""Same-process timing for the original and optional CLI routes.

Reported intervals are compared as exact rational log bounds. The timer is
an observation on this interpreter, not a performance guarantee. Use a new
output folder for each sample. An interrupted run can be replayed separately.
"""

import platform
import sys
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path

import factor  # Registers the sibling solvers before their imports.

# isort: split
from polish_cases import cases
from polish_study import BITS, cli, put, require, table


def solve(name, inp, root, method):
    proof = root / (name + "-" + method + ".json")
    result, cpu, wall = cli("solve", inp, proof, "--bits", BITS, "--backend", method)
    replay, cpu2, wall2 = cli("verify", inp, proof, "--backend", method)
    require(replay == result | {"action": "Rechecked"}, "verify differs")
    row = {
        "case": name,
        "method": method,
        "solve_cpu_ns": cpu,
        "solve_wall_ns": wall,
        "verify_cpu_ns": cpu2,
        "verify_wall_ns": wall2,
        "K_lower": result["chosen"]["K"][0],
        "K_upper": result["chosen"]["K"][1],
    }
    return row, result


def timing(out, names):
    out.mkdir()
    rows = []
    print(platform.python_implementation(), sys.version.split()[0], platform.machine())
    for name, data in cases():
        if name not in names:
            continue
        inp = out / (name + ".json")
        put(inp, (factor.encode(data) + "\n").encode(), True)
        old, a = solve(name, inp, out, "cyclic")
        new, b = solve(name, inp, out, "polish")
        compare = b["comparison"]["chosen"]
        require(
            max(F(a["chosen"]["K"][0]), F(compare["K"][0]))
            <= min(F(a["chosen"]["K"][1]), F(compare["K"][1])),
            "independent cyclic check disagrees",
        )
        rows.extend((old, new))
        print(
            name,
            "cyclic/polish solve_cpu_s",
            old["solve_cpu_ns"] / 1e9,
            new["solve_cpu_ns"] / 1e9,
            "verify_cpu_s",
            old["verify_cpu_ns"] / 1e9,
            new["verify_cpu_ns"] / 1e9,
            flush=True,
        )
        put(out / (name + ".csv"), table(rows[-2:]), True)
    require(len(rows) == 2 * len(names), "unknown timing case")
    put(out / "times.csv", table(rows), True)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("cases", nargs="*", default=["five", "mixed32", "wave", "cloud"])
    opt = ap.parse_args()
    timing(opt.output, opt.cases)
