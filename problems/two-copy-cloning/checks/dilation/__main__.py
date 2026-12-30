"""Test local channel realizations for two-copy quantum cloning."""

import argparse
import json
import sys
from fractions import Fraction as Q

from geometry import decimal
from geometry import report as budget_report
from model import Model, exact, tables
from proof import verify
from sharp import direct

CUT = Q(1, 8)


def local_cuts(chosen, bound):
    return tuple(bound if str(k) in chosen else Q(1) for k in (1, 2))


def summary(obj):
    games = {who: tables(obj, who) for who in ("alice", "bob")}
    rows = []
    print("Designated player at 01, then 10. Both players must pass their local tests.")
    for p, q in (("alice", "alice"), ("alice", "bob"), ("bob", "alice"), ("bob", "bob")):
        a = direct(games["alice"], (CUT if p == "alice" else 1, CUT if q == "alice" else 1))
        b = direct(games["bob"], (CUT if q == "bob" else 1, CUT if p == "bob" else 1))
        verdict = "no" if "no" in (a[0], b[0]) else "yes" if a[0] == b[0] == "yes" else "unknown"
        rows.append(verdict)
        print(f"  {p:5}  {q:5}   {verdict:7}    Alice {a[0]}, Bob {b[0]}")
    if "yes" in rows:
        print("These channels have score at most the cubic benchmark for every initial state.")
    elif "unknown" in rows:
        print("Undecided. Use the local search or supply a certificate.")
    else:
        print("All four designations fail. The angle theorem gives no score conclusion.")


def run():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    for cmd, desc in [
        ("pair", "try the four designations with exact direct tests"),
        ("test", "check one player's effects directly"),
        ("search", "find rational bounds, with independent verification"),
        ("verify", "check the supplied bounds with exact arithmetic"),
    ]:
        arg = sub.add_parser(cmd, help=desc)
        arg.add_argument("channels", help="response JSON, or - to read standard input")
        if cmd == "verify":
            arg.add_argument("proof", help="search report JSON, or - to read standard input")
        if cmd != "pair":
            arg.add_argument("--player", required=True, choices=["alice", "bob"])
            arg.add_argument(
                "--wires",
                choices=("none", "1", "2", "12"),
                default="12",
                help="mixed output positions requiring the angle test",
            )
            arg.add_argument(
                "--cut",
                default="1/8",
                help="rational cutoff on the reflection anticommutator divided by two",
            )
        if cmd == "search":
            arg.add_argument("--json", action="store_true", help="emit a replayable certificate")
    budget = sub.add_parser(
        "budget", help="certify the noise tradeoff at one or both mixed questions"
    )
    group = budget.add_mutually_exclusive_group()
    group.add_argument(
        "--endpoint", default="0", help="allowed endpoint diamond distance in [0,1]"
    )
    group.add_argument("--equal", action="store_true", help="use one budget for both distances")
    budget.add_argument("--cut", default="1/8", help="rational upper cutoff h in [-1,1]")
    budget.add_argument(
        "--trial", help="test this mixed budget, or this common budget with --equal"
    )
    args = p.parse_args()
    if args.action == "budget":
        cut = Q(args.cut)
        exact.require(-1 <= cut <= 1, "cut must be in [-1,1]")
        e, t = Q(args.endpoint), Q(args.trial) if args.trial is not None else None
        exact.require(0 <= e <= 1 and (t is None or 0 <= t <= 1), "budget outside [0,1]")
        budget_report(cut, None if args.equal else e, t)
        return
    exact.require(
        args.channels != "-" or getattr(args, "proof", None) != "-", "use stdin only once"
    )
    obj = exact.read(args.channels)
    if args.action == "pair":
        summary(obj)
        return
    bound = Q(args.cut)
    exact.require(-1 <= bound <= 1, "cut must be in [-1,1]")
    cuts = local_cuts(args.wires, bound)
    data = tables(obj, args.player)
    if args.action == "test":
        code, reason = direct(data, cuts)
        print(code.upper(), "—", reason)
        return
    decision, reason = direct(data, cuts)
    setting = {"player": args.player, "cuts": [str(x) for x in cuts]}
    model = None
    if args.action == "verify":
        report = exact.read(args.proof)
        exact.keys(report, ["player", "cuts", "certificate"])
        exact.require(
            all(report[k] == v for k, v in setting.items()), "report settings differ from request"
        )
    elif decision == "yes":
        report = setting | {"certificate": "direct"}
    else:
        from interior import search

        model = Model(data, cuts)
        report = setting | {"certificate": search(model)}
    if report["certificate"] == "direct":
        exact.require(decision == "yes", "the direct test does not certify feasibility")
        lo = hi = Q(1)
    else:
        lo, hi = verify(model or Model(data, cuts), report["certificate"])
        if decision == "yes":
            exact.require(hi == 1, "certificate conflicts with direct test")
            lo = Q(1)
        elif decision == "no":
            exact.require(lo < 1, "certificate conflicts with direct test")
    if getattr(args, "json", False):
        print(json.dumps(report, separators=(",", ":")))
        return
    print("Largest feasible fraction after mixing with white noise")
    print(
        f"  {decimal(int(lo * 10**10), 10)} <= visibility <= {decimal(-int((-hi * 10**10) // 1), 10)}"
    )
    print(f"  Exact lower bound {lo}")
    print(f"  Exact upper bound {hi}")
    if lo == 1:
        print("YES — the original channels meet this local test.")
    elif hi < 1:
        print("NO — the original channels fail this local test.")
    elif decision == "no":
        print("NO —", reason)
    else:
        print("UNDECIDED — the enclosure reaches one without proving feasibility there.")


if __name__ == "__main__":
    try:
        run()
    except (ArithmeticError, ValueError, OSError, RecursionError) as exc:
        sys.exit(f"error: {exc}")
