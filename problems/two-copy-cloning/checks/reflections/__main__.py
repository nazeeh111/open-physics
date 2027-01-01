"""Bound a fixed Hermitian control or optimize over the family for paired weights."""
import argparse
import json
from pathlib import Path
from runpy import run_path
import sys

core = run_path(str(Path(__file__).with_name("gates.py")))
paired = run_path(str(Path(__file__).with_name("paired.py")))
Q = core["Q"]
require = core["require"]


def unique(pairs):
    d = dict(pairs)
    require(len(pairs) == len(d), "duplicate field")
    return d


def parse(args):
    if args.span is None:
        return core["read_normal"](args.normal), {"normal": args.normal, "format": "reflection-1"}
    require(not args.normal, "give one normal or use --span")
    vectors = json.loads(args.span)
    return core["Subspace"](vectors), {"basis": vectors, "format": "subspace-1"}


def format_number(z, digits):
    a, b = divmod(z, 10**digits)
    return f"{a}.{b:0{digits}d}"


def verify(report):
    require(type(report) is dict and report.get("format") in ("reflection-1", "subspace-1"),
            "unknown certificate format")
    key = "normal" if report["format"] == "reflection-1" else "basis"
    require(set(report) == {"format", key, "weights", "digits", "interval", "state"},
            "invalid certificate fields")
    d = report["digits"]
    require(type(d) is int and 1 <= d <= 36, "invalid precision")
    require(type(report[key]) is list and type(report["weights"]) is list,
            "invalid parameters")
    n = (core["read_normal"] if key == "normal" else core["Subspace"])(report[key])
    w = core["read_weights"](report["weights"])
    require(type(report["interval"]) is list, "invalid interval")
    lo, hi = report["interval"]
    require(type(lo) is type(hi) is int and 0 <= lo < hi <= 10**d and hi-lo == 1,
            "bad interval")
    require(type(report["state"]) is list and len(report["state"]) == 1 and
            type(report["state"][0]) is list, "one pure state required")
    require(core["bound_from_blocks"](n, w, hi, 10**d), "upper test failed")
    value = core["score"](n, report["state"][0], w)
    require(Q(lo, 10**d) < value <= Q(hi, 10**d), "lower witness failed")


def display(report):
    p = report["weights"]
    d = report["digits"]
    x, y = (format_number(k, d) for k in report["interval"])
    if "normal" in report:
        print("Normal    ", "  ".join(map(str, report["normal"])))
    else:
        print("Negative eigenspace of dimension", len(report["basis"]))
        for row in report["basis"]:
            print("  ", *row)
    print("Weights   ", "    ".join(f"{q} {v}" for q, v in zip(("00", "01", "10", "11"), p)))
    print("Fixed decoders, all initial states")
    print(f"  ({x}, {y}]")
    print("Forward Bell contractions verified the lower witness.")
    print("Hermitian elimination verified the upper endpoint.")


def paired_report(report, emit=False, add_state=False):
    # Verify the bracket independently of any supplied state.
    require(type(report) is dict, "invalid paired certificate")
    data = {k: v for k, v in report.items() if k != "state"}
    count = paired["verify"](data)
    if add_state or "state" in report:
        p = Q(report["endpoint"])
        q = Q(1, 2)-p
        w = core["integers"]([p, q, q, p])
        n = [(x, 0) for x in report["normal"]]+[(0, 0)]
        lo, hi = report["interval"]
        scale = 10**(report["digits"]+1)
        if add_state:
            report["state"] = [core["surpass"](n, w, lo, scale)]
        state = report["state"]
        require(type(state) is list and len(state) == 1 and type(state[0]) is list,
                "one pure state required")
        require(Q(lo, scale) < core["score"](n, state[0], w) <= Q(hi, scale),
                "state fails the paired witness test")
    if emit:
        print(json.dumps(report))
        return
    d = report["digits"]+1
    a, b = report["interval"]
    p = Q(report["endpoint"])
    print("Endpoint weight", p, "on each of 00 and 11.")
    print("Mixed weight", Q(1, 2)-p, "on each of 01 and 10.")
    print("Optimum over common Hermitian controls and all initial states")
    print(f"  ({format_number(a, d)}, {format_number(b, d)}]")
    print("A normal beating the lower endpoint")
    print("  ", *report["normal"])
    print("Upper test verified on", count, "Bernstein boxes including split parents.")
    if "state" in report:
        print("Forward Bell contractions also verified the supplied state.")


def main():
    # A 128-row integer elimination can give a witness with large coordinates.
    if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 40000:
        sys.set_int_max_str_digits(40000)
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    for mode in ("solve", "channels"):
        command = commands.add_parser(mode)
        command.add_argument("normal", nargs="*", help="three or four entries, each a or a,b for a+ib")
        command.add_argument("--span", metavar="VECTORS",
                             help="JSON list of independent vectors spanning the negative eigenspace")
        if mode == "solve":
            command.add_argument("--weights", nargs=4, default=["1"]*4, metavar=("00", "01", "10", "11"))
            command.add_argument("--digits", default=14, type=int, help="1 to 36 decimal places")
            command.add_argument("--json", action="store_true", help="export a certificate with a state")
    sweep = commands.add_parser("paired", help="bound the optimum over common Hermitian controls")
    sweep.add_argument("endpoint", help="probability of each endpoint, strictly between 0 and 1/2")
    sweep.add_argument("--digits", type=int, default=10, help="1 to 32 decimal places")
    sweep.add_argument("--json", action="store_true", help="write the bracket and lower direction")
    sweep.add_argument("--state", action="store_true", help="also construct and play a physical state")
    check = commands.add_parser("verify")
    check.add_argument("file", help="certificate file or - for standard input")
    args = parser.parse_args()
    try:
        if args.mode == "verify":
            data = sys.stdin.read() if args.file == "-" else Path(args.file).read_text(encoding="utf-8")
            report = json.loads(data, object_pairs_hook=unique)
            if type(report) is dict and report.get("format") == "paired-1":
                paired_report(report)
            else:
                verify(report)
                display(report)
        elif args.mode == "paired":
            p = core["rational"](args.endpoint)
            paired_report(paired["certificate"](p, args.digits), args.json, args.state)
        elif args.mode == "channels":
            print(json.dumps(core["channels"](parse(args)[0]), separators=(",", ":")))
        else:
            n, gate = parse(args)
            p = core["read_weights"](args.weights)
            lo, hi, state = core["solve"](n, p, args.digits)
            report = dict(**gate, weights=args.weights,
                          digits=args.digits, interval=[lo, hi], state=[state])
            verify(report)
            if args.json:
                print(json.dumps(report, separators=(",", ":")))
            else:
                display(report)
    except (OSError, TypeError, ValueError, ArithmeticError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
