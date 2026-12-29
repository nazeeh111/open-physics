"""Replay the mathematical checks offline, with optional figure and PDF builds.

Python 3.11 or later and NumPy 2.0 or later. Works from any directory.
Lean uses its own pinned project. See lean/README.md.
"""

import argparse
import csv
import os
import platform
import re
import subprocess
import sys
from io import StringIO
from math import isclose
from pathlib import Path

from cost import Model, examples, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

# Tests run in independent interpreters to keep random streams and global
# array settings separate. -O ensures a Python assert cannot carry the proof.
SUITES = (
    "physical",
    "cost",
    "spectrum",
    "states",
    "thermal",
    "rains",
    "odd",
    "odd_benchmark",
    "eighth",
    "twelve",
    "proof14",
    "channel",
    "spin_test",
    "scales",
    "instrument",
    "entropy",
    "clifford",
    "correction",
    "phase",
    "kappa",
    "matrix",
    "product",
    "axes",
    "sectors",
    "triples",
    "grid",
    "locality",
    "locality_general",
    "clock",
    "time_power",
    "interpolate",
    "gibbs",
    "degree",
    "chain",
    "overlap",
    "window",
    "random_pauli",
    "exchange",
    "pulse_profile",
    "orbits",
    "array_ground",
    "shared",
    "banks",
    "focus",
)


def published_numbers():
    buf = StringIO()
    examples(buf)
    expected = list(csv.reader(StringIO(buf.getvalue())))
    actual = list(csv.reader((HERE / "examples.csv").read_text().splitlines()))
    require(
        len(expected) == len(actual) == 96 and actual[0] == expected[0], "CSV structure"
    )
    for i, (a, b) in enumerate(zip(actual[1:], expected[1:], strict=True), 2):
        require(
            len(a) == len(b) == 8 and a[:2] == b[:2] and a[-1] == b[-1],
            ("CSV labels", i),
        )
        for j in range(2, 7):
            # Permit one unit in the last decimal for platform-specific rounding.
            atol = 1.01e-10 if j < 4 else 1.01e-8
            require(
                isclose(float(a[j]), float(b[j]), abs_tol=atol, rel_tol=0),
                ("CSV entry", i, j),
            )
    text = (ROOT / "paper/initial.tex").read_text()
    body = text.split("% begin m32\n", 1)[1].split("% end m32", 1)[0]
    points = [
        (float(x), float(y)) for x, y in re.findall(r"\(([\d.]+),([\d.]+)\)", body)
    ]
    require(
        len(points) == 80 and points[0] == (0, 0) and points[-1] == (1, 15),
        "figure grid",
    )
    model = Model([1] * 32)
    for i, (x, y) in enumerate(points):
        require(i == 0 or x > points[i - 1][0], ("coordinate order", x))
        require(abs(model.at(x).upper - y) < 7e-7, ("manuscript curve", x, y))
    print(
        f"Verified {len(actual) - 1} table rows and {len(points)} manuscript coordinates.",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--figure", action="store_true", help="also run the JavaScript checks with Node"
    )
    parser.add_argument(
        "--paper",
        action="store_true",
        help="also extract the TeX source and compile with pdfLaTeX",
    )
    parser.add_argument(
        "--match",
        action="store_true",
        help="include --paper and require the exact local PDF and archive bytes",
    )
    args = parser.parse_args()
    for key in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OMP_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
    ):
        os.environ[key] = "1"
    if sys.version_info < (3, 11):
        parser.error("Use Python 3.11+.")
    try:
        import numpy as np
    except ModuleNotFoundError:
        parser.error("Install NumPy 2.0+ in the same interpreter.")
    if int(np.__version__.split(".", 1)[0]) < 2:
        parser.error("Use NumPy 2.0+.")
    print(f"Python {platform.python_version()}, NumPy {np.__version__}.", flush=True)
    command = [sys.executable, "-OB", "-Werror"]
    for name in SUITES:
        print(f"\n[{name}]", flush=True)
        extra = ["--check"] if name == "cost" else []
        subprocess.run(
            [*command, str(HERE / f"{name}.py"), *extra], cwd=ROOT, check=True
        )
    published_numbers()
    if args.figure:
        subprocess.run(["node", str(HERE / "figure.mjs")], cwd=ROOT, check=True)
    if args.paper or args.match:
        extra = ["--match"] if args.match else []
        subprocess.run([*command, str(HERE / "paper.py"), *extra], cwd=ROOT, check=True)
    print(
        f"\nPassed {len(SUITES)} mathematical checks and all selected artifact checks."
    )
    print("The formal product proof has a separate Lean build. See lean/README.md.")


if __name__ == "__main__":
    main()
