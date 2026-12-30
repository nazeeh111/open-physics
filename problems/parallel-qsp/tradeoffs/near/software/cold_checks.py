"""Adversarial checks for the exact tie verifier and the public command line."""

import subprocess
import sys
from copy import deepcopy
from json import dumps, loads
from pathlib import Path
from unittest.mock import patch

import near_cert as ties

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / "cases" / "ties.json"


def check(test, *items):
    if not test:
        raise ArithmeticError(items)


def forbidden(*args, **kw):
    raise RuntimeError("a numerical root proposal was used during verification")


def verify_row(rec):
    # The chosen job has n=10^12, r=2 and m near the solution of the
    # balancing equation. Only its recorded brackets may be used.
    with (
        patch.object(ties, "proposals", forbidden),
        patch.object(ties, "localcontext", forbidden),
    ):
        truth = ties.case(12, 2, "two", True, rec)
    check(dumps(rec, sort_keys=True) == dumps(truth, sort_keys=True), "changed claims")


def negative():
    src = loads(DATA.read_text(encoding="utf8"))
    (record,) = [
        x for x in src if x["method"] == "balanced" and x["n"] == 10**12 and x["r"] == 2
    ]
    verify_row(record)
    changes = [
        ("b", [0, 0]),
        ("xi", [0, 0]),
        ("u", [1, 1]),
        ("u", [True, False]),
        ("m", 3),
        ("m", False),
        ("z", [0, 1]),
        ("scale_bits", 3),
        ("optimal_cost", [0, 0]),
        ("normalized_probe", "zero"),
        ("split", [[0, 0, 0]]),
        ("tried", -1),
        ("n", 10**15),
    ]
    for key, val in changes:
        row = deepcopy(record)
        row[key] = val
        try:
            verify_row(row)
        except ArithmeticError:
            continue
        raise ArithmeticError("undetected mutation of " + key)
    print(len(changes), "altered or malformed claims rejected without numerical proposals")


def cli():
    def invoke(program, args, stdin=None, good=True):
        out = subprocess.run(
            [sys.executable, "-BSO", str(ROOT / program), *args],
            text=True,
            input=stdin,
            capture_output=True,
        )
        check(
            (out.returncode == 0) == good and "Traceback" not in out.stderr,
            program,
            args,
            out.stderr,
        )
        return out.stdout

    data = ["72", "28", "10", "9"]
    split = invoke("universal.py", data)
    check(loads(split)["rows"] == [[6, 8, 3], [2, 7, 3], [2, 5, 2]])
    args = data + ["-", "--sites", '[["7/8","1/8"],["-7/8","1/8"]]', "--bits", "64"]
    summary = loads(invoke("norms.py", args, split))
    l, h = summary["log_K"]
    check(0 <= l <= h and (h - l) << 64 <= 1 << summary["denominator_power"])
    invoke("norms.py", args, split.replace("[6,8,3]", "[6,8,2]"), False)
    invoke("universal.py", data + ["--verify", "-"], '{"rows":[],"rows":[]}', False)
    print("Two live CLI examples and two deliberate failures verified")


if __name__ == "__main__":
    negative()
    cli()
