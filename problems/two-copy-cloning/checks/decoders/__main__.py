"""Calculate strategy values or test responses to a given state."""
import argparse
import json
from pathlib import Path
from runpy import run_path
import sys
from fractions import Fraction as Q


def module(name):
    return run_path(str(Path(__file__).with_name(name + ".py")))


W, S = module("weights"), module("responses")


def floor_string(x, n):
    a, b = divmod(x, 10**n)
    return f"{a}.{b:0{n}d}"


def interval(x, y, n):
    a, b = x*10**n, y*10**n
    return f"[{floor_string(a//1, n)}, {floor_string(-(-b//1), n)}]"


def read_json(path):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate JSON key")
        return result
    s = sys.stdin.read() if path == "-" else Path(path).read_text(encoding="utf-8")
    return json.loads(s, object_pairs_hook=unique, parse_float=str)


def report(data, emit=False):
    scores = W["verify"](data)
    if emit:
        print(json.dumps(data, indent=2))
        return
    d, n = data["dimension"], data["digits"]
    weights = W["normalize"]([data["weights"][x] for x in W["ORDER"]])
    print(f"Local wire dimension {d}. Relative weights in question order")
    print("  " + "    ".join(k + "  " + str(data["weights"][k]) for k in W["ORDER"]))
    for row, probs in zip(data["results"], scores):
        label = row["family"]
        bound = f'({floor_string(row["lower"], n)}, {floor_string(row["upper"], n)}]'
        print(f"{label.capitalize():6}  {bound}")
        print("  Witness  " + interval(W["dot"](weights, probs), W["dot"](weights, probs), n))
    if d == 2:
        a, b = data["results"]
        if a["lower"] >= b["upper"]:
            print("The cycle gives the higher value.")
        elif b["lower"] >= a["upper"]:
            print("Reuse gives the higher value.")
        else:
            print("The intervals overlap. This comparison leaves ties possible.")
    print("Both interval tests passed for each listed family.")
    if all(weights):
        print("These family values are lower bounds for the unrestricted game.")
    else:
        print("On this boundary reuse attains the unrestricted value.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="command", required=True)
    weight = modes.add_parser("weights", help="enclose the weighted optima")
    weight.add_argument("rates", nargs="*", metavar="WEIGHT",
                        help="four nonnegative ratios in order 00 01 10 11 (default uniform)")
    weight.add_argument("--dimension", type=int, default=2, help="wire dimension, 2 for qubits")
    weight.add_argument("--digits", type=int, default=14, help="decimal places from 1 to 50")
    weight.add_argument("--json", action="store_true", help="emit a replayable certificate")
    replay = modes.add_parser("verify", help="verify an exported weights certificate")
    replay.add_argument("file", help="file or - for standard input")
    show = modes.add_parser("template", help="print editable state amplitudes as JSON")
    show.add_argument("t", nargs="?", default="5/13", help="rational paired parameter in (0,1)")
    state = modes.add_parser("state", help="test the four responses to one state")
    state.add_argument("file", help="template-format JSON file or - for standard input")
    state.add_argument("--digits", type=int, default=12, help="display precision (1 to 50)")
    a = parser.parse_args()
    try:
        if a.command == "verify":
            report(read_json(a.file))
        elif a.command == "weights":
            report(W["calculate"](a.rates or ["1"]*4, a.dimension, a.digits), a.json)
        elif a.command == "template":
            print(json.dumps(S["export"](S["paired"](W["number"](a.t))), indent=2))
        else:
            if not 1 <= a.digits <= 50:
                raise ValueError("choose between 1 and 50 digits")
            data = S["read"](read_json(a.file), lambda s: W["number"](s, limit=420))
            scores = S["assess"](data, a.digits)
            print("Question    Optimum interval                             Cycle response")
            for q, (value, low, high, status) in scores.items():
                print(f"{q}          {interval(low, high, a.digits):44} {status}")
                if value != high:
                    print("            Cycle " + interval(value, value, a.digits))
            print("The state is fixed. Undecided means that a mixed upper estimate has slack.")
    except (OSError, ValueError, ArithmeticError, RecursionError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
