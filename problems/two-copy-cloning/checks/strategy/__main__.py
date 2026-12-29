"""Portable exact comparisons for one supplied family of cloning responses."""

import argparse
import json
import sys

from exact import parse, read, require, show


def run():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="task", required=True)
    for task, desc in [
        ("solve", "optimize over every input for the given channels"),
        ("score", "test a supplied pure or mixed input by forward contraction"),
        ("verify", "recheck the polynomial, threshold, interval and witness"),
    ]:
        arg = sub.add_parser(task, help=desc)
        arg.add_argument("channels", help="response JSON file, or - for standard input")
        if task != "solve":
            arg.add_argument("data", help="report or state JSON file, or - for standard input")
        if task != "verify":
            arg.add_argument(
                "--threshold",
                default="cubic",
                help="cubic (default), exact decimal, or fraction in [0,1]",
            )
            arg.add_argument("--digits", type=int, default=12, help="1 to 100 decimal places")
            arg.add_argument("--json", action="store_true", help="emit machine-readable output")
    args = p.parse_args()
    require(args.channels != "-" or getattr(args, "data", None) != "-", "use stdin only once")
    game = parse(read(args.channels))
    if args.task == "solve":
        from optimize import solve

        report = solve(game, args.threshold, args.digits)
        label = "Best score for these channels"
    else:
        data = read(args.data)
        if args.task == "verify":
            from replay import verify

            verify(game, data)
            report = data
            label = "Verified best score for these channels"
        else:
            from forward import score

            if type(data) is dict:
                require("state" in data, "expected a report with a state or a list of vectors")
                data = data["state"]
            report = score(game, data, args.threshold, args.digits)
            label = "Score of the supplied state"
    if getattr(args, "json", False):
        print(json.dumps(report, separators=(",", ":")))
        return
    print(f"{label} {show(report['interval'], report['digits'])}")
    target = report["threshold"]
    if target == "cubic":
        target = "the cubic benchmark (largest root of t^3 - 14t^2 + 47t - 26, divided by 16)"
    word = {"equal": "equals", "above": "exceeds", "below": "is below"}[report["relation"]]
    print(f"The exact score {word} {target}.")
    if args.task == "solve":
        print("Use --json for the polynomial factors and a replayable input state.")


if __name__ == "__main__":
    try:
        run()
    except (OSError, ValueError, ArithmeticError, RecursionError) as exc:
        sys.exit(f"error: {exc}")
