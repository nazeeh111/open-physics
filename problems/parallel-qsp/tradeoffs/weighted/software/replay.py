"""Replay all published certificates and compare their printed results."""
import argparse
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
NUMBERS = (
    ("study", "expected"),
    ("explicit_check", "explicit"),
    ("verify_factor", "verify_factor"),
    ("three_site_check", "three_site"),
    ("eight", "eight"),
    ("seven", "seven"),
    ("wide", "wide"),
    ("outlier", "outlier"),
    ("counter", "counter"),
    ("two", "two"),
)
FIGURES = (("plot", "windows"), ("scores", "counts"), ("poisson", "poisson"))


def replay(program, expected, extra=()):
    command = [sys.executable, "-BSO", str(HERE / (program + ".py")), *extra]
    output = subprocess.check_output(command, cwd=HERE)
    if output != expected.read_bytes():
        raise ArithmeticError(f"Unexpected output for {program}.py")
    print("matched", expected.name, flush=True)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--match",action="store_true",help="also regenerate all search records")
    args = arg.parse_args()
    for program, result in NUMBERS:
        extra = ["--match"] if args.match and program == "study" else []
        replay(program, HERE / (result + ".txt"), extra)
    source = HERE.parent.parent if HERE.parent.name == "anc" else HERE.parent
    for program, part in FIGURES:
        replay(program, source / ("figure-" + part + ".tex"))
    print("All arithmetic checks and numerical figures matched.")


if __name__ == "__main__":
    main()
