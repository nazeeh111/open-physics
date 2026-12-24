#!/usr/bin/env python3
"""Recheck the unrestricted two-copy interval and compare exact thresholds."""

import argparse
from contextlib import redirect_stdout
from fractions import Fraction
import json
from pathlib import Path
import re
from runpy import run_path
import sys
import subprocess

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "certificate"


def threshold(text):
    # Avoid implicit binary64 conversion and ambiguous units such as percentages.
    if not re.fullmatch(r"[0-9]+(?:\.[0-9]+|/[0-9]+)?", text):
        raise argparse.ArgumentTypeError("use a decimal or fraction in [0,1]")
    try:
        x = Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError("invalid fraction") from exc
    if not 0 <= x <= 1:
        raise argparse.ArgumentTypeError("the probability must be between 0 and 1")
    return x


def decimal(x, upward=False, places=20):
    scale = 10**places
    a, remainder = divmod(x.numerator * scale, x.denominator)
    i, f = divmod(a + int(upward and remainder != 0), scale)
    return f"{i}.{f:0{places}d}"


def compare(x, upper, cubic, strict=False):
    """Describe the unrestricted VALUE relative to x. It may exceed the strategy."""
    # The cubic is strictly increasing on [9,10] and brackets zero there.
    # Direct substitution remains exact inside the printed lower enclosure.
    if 16*x < 9 or (16*x < 10 and cubic(16*x) < 0):
        return "strictly above"
    if upper == x:
        return "strictly below" if strict else "at most"
    if upper < x:
        return "strictly below"
    return "unresolved"


def receipt(lo, hi, upper, cubic, targets, *, strict=False):
    if not (9 <= 16*lo < 16*hi <= 10 and cubic(16*lo) < 0 < cubic(16*hi)):
        raise ValueError("invalid cubic bracket")
    if not hi <= upper <= 1:
        raise ValueError("upper bound overlaps or contradicts the strategy bracket")
    return {
        "status": "recomputed bounds",
        "strategy_open_interval": [str(lo), str(hi)],
        "upper": str(upper),
        **({"upper_strict": True} if strict else {}),
        "upper_rounded_up": decimal(upper, True),
        "gap_open_interval": [str(upper-hi), str(upper-lo)],
        "gap_outward_decimal": [decimal(upper-hi), decimal(upper-lo, True)],
        "comparisons": [
            {"threshold": str(x), "value": compare(x, upper, cubic, strict)} for x in targets
        ],
    }


def extended_receipt(lo, hi, cubic, targets, inputs_only, from_ledger):
    """Use the same functions as extended/bound.py, with one Schur order."""
    b = run_path(str(CERT / "extended" / "bound.py"))
    l, pay, corr = b["L"], b["PAY"], b["CORR"]
    doc = l["read_source"]()
    if inputs_only:
        pay["data"](doc)
        corr["read"]()
        out = {"status": "inputs checked, upper not replayed", "labels": len(doc["labels"]),
               "strategy_open_interval": [str(lo), str(hi)]}
    else:
        tags = l["labels"](doc)
        raw = l["supplied"]() if from_ledger else b["expand"](doc, tags)
        diag, large, small = l["reduce_ledger"](tags, raw)
        fees = pay["verify"](doc)
        inc, rem = corr["correction"](large, small)
        upper = corr["final"](diag, inc, rem, fees, corr["projection"](doc))
        out = receipt(lo, hi, upper, cubic, targets)
        if from_ledger:
            out["status"] = "recomputed from signed coefficient ledger"
        out["ledger_sha256"] = l["LEDGER"]
    out.update(game="unrestricted two-copy quantum cloning", certificate_sha256=l["SOURCE"],
               input_cost=l["COST"], diagonal_sha256=pay["SHA"], correction_sha256=corr["SHA"])
    return out


def projected_receipt(lo, hi, cubic, targets, inputs_only, from_ledger):
    """Verify the shifted squares in both pivot orders before reporting a bound."""
    engine = CERT / "expanded" / "bound.py"
    b = run_path(str(engine))
    data, pay, shifts = b["LEDGER"], b["FEES"], b["P"]
    if inputs_only:
        doc = data["read_source"]()
        pay["data"](doc)
        shifts["read"]()
        data["validate"](data["supplied"]())
        out = {"status": "inputs checked, upper not replayed", "labels": len(doc["labels"]),
               "strategy_open_interval": [str(lo), str(hi)]}
    else:
        command = [sys.executable, "-IBu", str(engine), "--reverse"]
        if from_ledger:
            command.append("--from-ledger")
        last = ""
        with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                print(line, file=sys.stderr, end="", flush=True)
                last = line.rstrip()
            status = process.wait()
        if status:
            raise subprocess.CalledProcessError(status, command)
        upper = Fraction(shifts["TARGET"], 4*10**12)
        if last != f"Strict upper bound {upper}":
            raise ValueError("projected comparison did not report its strict trial bound")
        out = receipt(lo, hi, upper, cubic, targets, strict=True)
        if from_ledger:
            out["status"] = "recomputed from signed coefficient ledger"
        out["ledger_sha256"] = data["LEDGER"]
    out.update(game="unrestricted two-copy quantum cloning", certificate_sha256=data["SOURCE"],
               input_cost=data["COST"], diagonal_sha256=pay["SHA"], projection_sha256=shifts["SOURCE"])
    return out


def calculate(inputs_only, targets, *, diagonal=False, extended=False, projected=False,
              from_ledger=False):
    if sum([diagonal, extended, projected]) > 1:
        raise ValueError("choose just one certificate")
    if not __debug__:
        raise ValueError("the strategy checks require assertions. Run without -O")
    s = run_path(str(HERE / "strategies.py"))
    v = run_path(str(CERT / "variational.py"))
    stronger = run_path(str(HERE / "diagonal.py")) if diagonal else None
    # Keep the machine-readable stream separate from all replay traces.
    with redirect_stdout(sys.stderr):
        # Direct computational-basis replay of the 22-amplitude state, followed
        # by the separate characteristic polynomial and root isolation.
        run_path(str(HERE / "score.py"))["main"]()
        s["permutation_checks"]()
        lo, hi = s["bracket"]()
        if projected:
            return projected_receipt(lo, hi, s["cubic"], targets, inputs_only, from_ledger)
        if extended:
            return extended_receipt(lo, hi, s["cubic"], targets, inputs_only, from_ledger)
        if inputs_only:
            data, ref = v["preflight"](CERT)
            out = {"status": "inputs checked, upper not replayed", "labels": len(data["labels"]),
                   "strategy_open_interval": [str(lo), str(hi)]}
        else:
            if from_ledger:
                # Reuse the signed pre-elimination list checked by both expansions.
                data, ref = v["preflight"](CERT)
                base = Fraction(ref["upper"])
                del data
            else:
                base, ref = v["verified_upper"](CERT)
            upper = run_path(str(HERE / "reprice.py"))["refined_upper"](base, ref)
            if stronger:
                upper = stronger["revised"](upper)
            out = receipt(lo, hi, upper, s["cubic"], targets)
            if from_ledger:
                out["status"] = "recomputed from signed coefficient ledger"
            out["ledger_sha256"] = ref["ledger"]
        if stronger:
            if inputs_only:
                stronger["read"](HERE / "diagonal.json.gz", stronger["PAYMENTS"])
            out["diagonal_sha256"] = stronger["PAYMENTS"]
    out.update(game="unrestricted two-copy quantum cloning", certificate_sha256=ref["certificate"],
               input_cost=ref["input_cost"])
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--inputs-only", action="store_true",
                   help="quick strategy, file digest and input cost check. No upper claim")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--projected", action="store_true",
                       help="check the strict bound using shifted Gram squares (requires C++17)")
    group.add_argument("--extended", action="store_true",
                       help="check the earlier bound using signed residuals (requires C++17)")
    group.add_argument("--diagonal", action="store_true",
                       help="check the earlier diagonal bound (requires C++17)")
    p.add_argument("--from-ledger", action="store_true",
                   help="start with the pinned signed coefficients instead of regenerating them")
    p.add_argument("--threshold", type=threshold, action="append", default=[], metavar="X",
                   help="compare the value to X, e.g. 0.575 or 23/40. Repeat to share a replay")
    p.add_argument("--json", action="store_true", help="one JSON receipt on stdout, trace on stderr")
    args = p.parse_args()
    if args.inputs_only and args.from_ledger:
        p.error("--inputs-only does not run the ledger. Use at most one of these flags.")
    if args.inputs_only and args.threshold:
        p.error("comparison requires the full upper replay. Remove --inputs-only")
    try:
        result = calculate(args.inputs_only, args.threshold, diagonal=args.diagonal,
                           extended=args.extended, projected=args.projected,
                           from_ledger=args.from_ledger)
    except (AssertionError, ValueError, KeyError, OSError, EOFError, TypeError, ArithmeticError,
            subprocess.CalledProcessError) as exc:
        p.exit(2, f"Interval check failed ({type(exc).__name__}) {exc}\n")
    if args.json:
        print(json.dumps(result, sort_keys=True, indent=2))
        return
    print(result["game"].capitalize(), "·", result["status"])
    print("Certificate SHA-256", result["certificate_sha256"])
    print("Input cost", result["input_cost"])
    if args.diagonal or args.extended or args.projected:
        print("Diagonal SHA-256", result["diagonal_sha256"])
    if args.projected:
        print("Projection SHA-256", result["projection_sha256"])
    if args.extended:
        print("Correction SHA-256", result["correction_sha256"])
    if args.inputs_only:
        print(result["labels"], "labels. Omit --inputs-only to compute the upper bound.")
        return
    print("Achievable score τ/16 lies strictly between", *result["strategy_open_interval"])
    relation = "strictly below" if result.get("upper_strict") else "at most"
    print("Unrestricted value", relation, result["upper"], "(rounded up", result["upper_rounded_up"] + ")")
    print("Upper minus achievable score lies strictly between", *result["gap_outward_decimal"])
    for row in result["comparisons"]:
        print(row["threshold"], "·", row["value"])


if __name__ == "__main__":
    main()
