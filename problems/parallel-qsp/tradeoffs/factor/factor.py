"""Choose a polynomial split, check its continuous cost and budget a cyclic readout."""

import argparse
import json
import os
import sys
from fractions import Fraction as Q
from pathlib import Path
from tempfile import NamedTemporaryFile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
if not (BASE / "software/check.py").is_file():
    raise SystemExit("Place factor/ beside software/ in the tradeoffs checkout.")
sys.path[:0] = [
    str(HERE),
    *(
        str(BASE / d / "software")
        for d in ("", "triangles", "prices", "strip", "rates", "clusters")
    ),
]

import check
import proofs
from check import insist
from plan_check import parameters
from routing import (
    BUDGET,
    COUNT_MODES,
    JOB,
    METHODS,
    RESUMABLE,
    automatic,
    compatible,
    inventory,
    limits,
    translate,
)
from trials import bounds, rounded, totals

DEFAULT_POLICY = dict(eta=Q(1, 40), delta=Q(1, 20), tail=Q(0))
FIELDS = {"backend", "search", "exact", "bits", "interval", "moving", "row_limit", *BUDGET}


def encode(obj):
    def convert(x):
        insist(type(x) is Q, "unexpected certificate value")
        return str(x)

    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
        default=convert,
    )


def decode(content):
    return json.loads(
        content.decode("utf8"),
        object_pairs_hook=check.pairs,
        parse_float=check.invalid,
        parse_constant=check.invalid,
    )


def policy(args, saved=None):
    def setting(name):
        value = getattr(args, name)
        if value is not None:
            return value
        return Q(saved[name]) if saved is not None else DEFAULT_POLICY[name]

    return parameters(*(setting(name) for name in BUDGET))


def options(args, native=None):
    bits = args.bits
    interval = args.interval
    if native is not None and args.backend in COUNT_MODES:
        insist(type(native) is dict, "expected a native record")
        bits = native["bits"]
        if args.backend == "prices":
            interval = native["interval"]
    return dict(
        backend=args.backend,
        search=args.search or args.exact,
        exact=args.exact,
        bits=48 if bits is None else bits,
        interval=interval,
        moving=args.steps is not None,
        row_limit=80 if args.row_limit is None else args.row_limit,
        **dict(zip(BUDGET, map(str, policy(args)), strict=True)),
    )


def resolve(opts, data, pool):
    insist(
        type(opts) is dict
        and set(opts) == FIELDS
        and opts["backend"] in ("auto", *METHODS)
        and all(type(opts[k]) is bool for k in ("search", "exact", "interval", "moving"))
        and (opts["search"] or not opts["exact"])
        and type(opts["bits"]) is int
        and 8 <= opts["bits"] <= 4096
        and type(opts["row_limit"]) is int
        and opts["row_limit"] > 0,
        "invalid saved request",
    )
    p = parameters(*(opts[k] for k in BUDGET))
    insist(
        all(str(v) == opts[k] for v, k in zip(p, BUDGET, strict=True)), "noncanonical budget"
    )
    name = opts["backend"]
    why = "Requested explicitly."
    if name == "auto":
        name, why = automatic(
            data, pool, opts["search"], opts["moving"], opts["interval"], opts["row_limit"]
        )
    insist(not opts["interval"] or name == "prices", "--interval applies to prices only")
    insist(not opts["moving"] or name in RESUMABLE, "--steps applies to triangle, prices or polish")
    insist(name in COUNT_MODES or opts["bits"] == 48, "spurious precision")
    compatible(data, pool, name)
    return name, why


def bound_record(data, raw):
    insist(
        type(raw) is dict
        and set(raw) == {"format", "input", "request", "backend", "certificate"}
        and raw["format"] == JOB,
        "expected a factor record, use --native with a named backend for a standalone proof",
    )
    insist(encode(raw["input"]) == encode(data), "different input")
    return raw["request"], raw["certificate"]


def apply(args, opts, method):
    """Resume with saved semantics. Verification can strengthen a demand."""
    insist(args.backend in ("auto", method), "different backend")
    insist(args.steps is None or method in RESUMABLE, "--steps applies to triangle, prices or polish")
    if args.bits is not None:
        insist(
            method in COUNT_MODES and 8 <= args.bits <= 4096,
            "--bits needs a count method and an integer from 8 to 4096",
        )
        insist(opts["bits"] >= args.bits, "proof precision below requested minimum")
    if args.row_limit is not None:
        insist(args.row_limit == opts["row_limit"], "different row limit")
    insist(not args.interval or opts["interval"], "different interval mode")
    saved = tuple(Q(opts[k]) for k in BUDGET)
    requested = policy(args, opts)
    notes = []
    if args.command == "solve":
        insist(
            (not args.search or opts["search"])
            and (not args.exact or opts["exact"])
            and (args.bits is None or args.bits == opts["bits"])
            and requested == saved,
            "different solve settings, repeat the original request or use a new file",
        )
    else:
        for name, a, b in zip(BUDGET, saved, requested, strict=True):
            if a != b:
                notes.append(
                    f"Recomputing with --{name} changed from {a} to {b}. The file is unchanged."
                )
    return requested, notes


class File:
    """One writer per checkpoint. Never replace an unread or unverified record."""

    def __init__(self, args):
        self.src, self.dst = args.input, args.output
        insist(self.src.is_file(), "input must be a regular file")
        self.initial = self.src.read_bytes()
        self.data = decode(self.initial)
        self.previous = None
        self.wrote = False
        if self.dst is None:
            return
        if os.path.lexists(self.dst):
            self.regular()
            insist(
                args.command != "solve" or args.resume,
                "destination exists, use --resume or a fresh path",
            )
            self.previous = self.dst.read_bytes()
        else:
            insist(
                args.command == "solve" and self.dst.parent.is_dir(),
                "missing certificate or output directory",
            )
        self.unchanged()

    def regular(self):
        insist(
            not self.dst.is_symlink()
            and self.dst.is_file()
            and not self.dst.samefile(self.src),
            "choose a separate regular file",
        )

    def unchanged(self):
        insist(
            self.src.is_file() and self.src.read_bytes() == self.initial,
            "input changed during the run",
        )
        if self.dst is None:
            return
        if self.previous is None:
            insist(not os.path.lexists(self.dst), "destination appeared during the run")
        else:
            self.regular()
            insist(self.dst.read_bytes() == self.previous, "certificate changed during the run")

    def save(self, content):
        self.unchanged()
        if content == self.previous:
            return
        path = None
        try:
            with NamedTemporaryFile(dir=self.dst.parent, delete=False) as tmp:
                path = Path(tmp.name)
                tmp.write(content)
                tmp.flush()
                os.fsync(tmp.fileno())
            insist(path.read_bytes() == content, "temporary file changed")
            self.unchanged()
            if self.previous is None:
                os.link(path, self.dst)
            else:
                os.replace(path, self.dst)
            self.previous = content
            self.wrote = True
            self.unchanged()
        finally:
            if path is not None:
                path.unlink(missing_ok=True)


def guard_expansion(pool, proof, method):
    """Reject a short forged proof before expanding large compressed counts."""
    if pool is None:
        return
    n = sum(pool.values())
    if method == "strip":
        insist(len(proof["problem"]["roots"]) == n, "different root count")
    if method in ("matching", "direct"):
        insist(len(proof["polynomial"]) == 2 * n + 1, "different polynomial degree")


def finish(result, opts, args):
    if result.get("pending", False):
        return "pending", 3
    if result["exact_choice"]:
        return "optimal", 0
    exact = opts["exact"] or args.exact
    if result["complete"]:
        return "bounded", 4 if exact else 0
    return "feasible", 4 if exact or opts["search"] or args.search else 0


def execute(args):
    solving = args.command == "solve"
    planning = args.command == "inspect"
    insist(
        planning == (args.output is None),
        "inspect takes no output file, solve and verify require one",
    )
    insist(
        not args.native or (args.command == "verify" and args.backend != "auto"),
        "use --native with verify and a named backend",
    )
    insist(not args.resume or solving, "--resume is for solve")
    insist(
        args.steps is None or (args.command != "verify" and args.steps >= 0),
        "--steps needs a nonnegative solve budget",
    )
    f = File(args)
    data = f.data
    pool = inventory(data)
    loaded = f.previous is not None
    proof = None
    if loaded:
        saved = decode(f.previous)
        if args.native:
            proof = saved
            opts = options(args, saved)
        else:
            opts, proof = bound_record(data, saved)
        insist(type(proof) is dict, "expected a certificate object")
    else:
        opts = options(args)
    method, why = resolve(opts, data, pool)
    insist(
        not args.probes or method in COUNT_MODES,
        "--probes applies to triangle, prices, rows, cyclic or polish",
    )
    if loaded and not args.native:
        insist(saved["backend"] == method, "conflicting backend")
    params, notes = apply(args, opts, method)
    result = dict(
        backend=method,
        reason=why,
        k=data["k"],
        q=data["q"],
        target=("normalized squared product" if pool is not None else "supplied response"),
        settings=opts,
        assumptions=dict(zip(BUDGET, map(str, params), strict=True)),
        notices=notes,
    )
    if pool is not None:
        result.update(
            amplitude_degree=sum(pool.values()),
            spare_capacity=data["k"] * data["q"] - sum(pool.values()),
            site_count=len(pool),
            inventory=[[str(x), str(h), m] for (x, h), m in pool.items()],
        )
    else:
        result["response_degree"] = len(data["coefficients"]) - 1
    if loaded:
        guard_expansion(pool, proof, method)
    else:
        limits(data, pool, method, opts["search"])
    if planning:
        result["status"] = "preview"
        if method in COUNT_MODES:
            # Validate radius and slot constraints without solving.
            if "radius" in data:
                from row_model import inventory as box_data

                box_data(data, pool)
            if method == "rows":
                from row_model import short_list

                rows = short_list(data, pool, opts["row_limit"])
                insist(rows is not None, "too many legal row types, raise --row-limit")
                result["legal_rows"] = len(rows)
        f.unchanged()
        return 0, result

    target = translate(data, pool, method)
    verified = None

    def read_back(record):
        report = proofs.checked(target, pool, record, method, opts, params)
        if "budget" in report:
            totals(report["budget"], data["k"])
        probes = report.pop("_probes", None)
        if args.probes:
            if probes is None:
                proofs.witnesses(report, pool)
            else:
                report["probes"] = probes
        return report

    if loaded:
        verified = read_back(proof)
    changed = False
    if solving and (not loaded or verified.get("pending", False)):

        def save(doc):
            nonlocal verified, changed
            raw = dict(format=JOB, input=data, backend=method, request=opts, certificate=doc)
            content = (encode(raw) + "\n").encode("utf-8")
            saved = decode(content)
            insist(encode(saved) == encode(raw), "cannot reread the certificate")
            verified = read_back(saved["certificate"])
            # Render before publication to catch decimal conversion errors.
            encode(verified)
            f.save(content)
            changed = True

        final = proofs.build(target, pool, method, opts, proof, args.steps, save)
        if not changed or encode(final) != encode(decode(f.previous)["certificate"]):
            save(final)
    f.unchanged()
    result.update(verified)
    result["action"] = "Saved and verified" if f.wrote else "Rechecked"
    result["status"], rc = finish(result, opts, args)
    return rc, result


def cost_text(pair):
    a, b = pair
    return a if a == b else f"[{a}, {b}]"


def print_budget(result):
    p = result["assumptions"]
    budget = result["budget"]
    print(
        f"Ideal cyclic trials for total error {p['eta']}, failure probability {p['delta']}, external error {p['tail']}."
    )
    if budget["kind"] == "menu":
        for method, entry in sorted(budget["reports"].items()):
            n = entry["shots"]
            if n is None:
                print(f"{method} has no sampling margin.")
            else:
                print(
                    f"For {method}, {n:,} shots suffice at depth {entry['depth']} with bias <= {rounded(entry['bias'])}."
                )
        method = budget["selected"]
        info = budget["reports"][method]
        print(
            f"Lowest sufficient budget in the menu is {method} with {info['copies']:,} copies and <= {info['calls']:,} walk calls."
        )
        return
    if "compiled_multiplier" in budget:
        print(
            f"Compiled multiplier lies in {cost_text(budget['compiled_multiplier'])}. Additional rounding error <= {budget['rounding_upper']}."
        )
        if result["backend"] in ("carrier", "mesh"):
            print(f"Response error <= {budget['response_error_upper']}.")
        if budget["kind"] == "normalized-expansion":
            print(
                f"After normalizing the raw product, total implementation error <= {budget['bias_upper']}."
            )
    n = budget["range_runs"]
    if n is None:
        print("The deterministic error bound leaves no sampling margin.")
    else:
        note = (
            "with exact norms"
            if budget["kind"] == "normalized"
            else "with the compensated multiplier"
        )
        print(
            f"{n} independent trials suffice {note}. Each uses {result['k']} copies and query depth <= {budget['depth_upper']}."
        )
        print(f"Total copies {budget['copies']}, walk calls <= {budget['walk_calls_upper']}.")
    if "finite_divisors" in budget:
        v = budget["finite_divisors"]
        n = v["range_runs"]
        if n is None:
            print("The finite-divisor bias bound exhausts the margin. Refine the norm bounds.")
        else:
            print(
                f"With finite divisors, {n} trials suffice and the compensation bias is <= {v['bias_upper']}."
            )


def display(r, rc):
    method, k, q = r["backend"], r["k"], r["q"]
    if r["status"] == "preview":
        print(f"Proposed method {method} for {k} slots at degree cap {q}.")
        print(r["reason"])
        if "legal_rows" in r:
            print(f"{r['legal_rows']} legal row types.")
        print("Preview only. No split has been certified.")
        return
    print(f"{r['action']} {method} with {k} slots at degree cap {q}.")
    print(r["reason"], *r["notices"], sep="\n")
    if r.get("inventory"):
        print(
            f"Amplitude degree {r['amplitude_degree']} at {r['site_count']} sites, spare capacity {r['spare_capacity']}."
        )
    if r.get("scope"):
        print("Allocation claims concern the " + r["scope"] + ".")
    if "chosen" in r:
        print(
            f"Selected K lies in {cost_text(r['chosen']['K'])} and K^2 in {cost_text(r['chosen']['K2'])}."
        )
        if method == "polish":
            comp = r["comparison"]
            print(f"Continuous comparison with cyclic ({cost_text(comp['chosen']['K'])})"
                  f" gives {comp['result']}.")
            print(f"Recorded polish stage {r['stage']} of {r['stages']}.")
        if r["exact_choice"]:
            test = {
                "exact": "the neighboring row inequalities",
                "unit": "unit cost",
                "edge": "rounding along the forced line",
                "support": "the dual prices",
                "forced": "the slot constraints",
            }.get(r["criterion"], r["criterion"])
            if method == "clusters":
                test = "the cluster certificate"
            print(f"Optimal assignment certified by {test}.")
        elif r["complete"]:
            print(
                f"Minimum K lies in {cost_text(r['minimum']['K'])}. Exact optimality unresolved."
            )
        elif method == "rows":
            print(
                f"Minimum K lies in {cost_text(r['minimum']['K'])}. The relaxation leaves a larger gap than requested."
            )
        else:
            print("Feasible assignment. No global optimality proof.")
        if "log_K" in r:
            band = r["log_K"]
            pair = bounds(tuple(Q(x, 1 << band["denominator_power"]) for x in band["chosen"]))
            print(f"Natural log K lies in {cost_text(pair)}.")
        if "squared_ratio_upper" in r:
            print("Selected K^2 divided by its minimum is <= " + r["squared_ratio_upper"] + ".")
        if r.get("partitions") is not None:
            unit = "count tables" if method == "three" else "partitions"
            print(f"Checked {r['partitions']:,} {unit}.")
        if r.get("legal_rows") is not None:
            print(
                f"Checked {r['legal_rows']} legal row types and {r['parity_tests']} parity cuts."
            )
        if r.get("row_norms") is not None:
            print(f"The checker used {r['row_norms']} distinct slot norms plus the full norm.")
        if r.get("nodes") is not None:
            print(
                f"The checker visited {sum(r['nodes'].values())} tree nodes with {r['probe_tuples']} supporting probe tuples."
            )
        if r.get("legal_rare_tables") is not None:
            print(f"Checked {r['legal_rare_tables']:,} tables of the remaining sites.")
        if "rows" in r:
            rows = r["rows"]
            print(f"Rows use {r['row_order']}.")
            if "inventory" in r and rows and type(rows[0]) is dict and len(r["inventory"]) <= 8:
                print(
                    "  Site columns (real part, squared height)",
                    " ".join(f"({x}, {h})" for x, h, _ in r["inventory"]),
                )
            if len(rows) <= 8 and (method != "polish" or len(r["inventory"]) <= 12):
                for row in rows:
                    if type(row) is dict:
                        print(f"  {row['times']} x {row['counts']}")
                    else:
                        print(" ", row)
            else:
                print(f"Use --json to see all {len(rows)} rows.")
        if "probes" in r:
            p = r["probes"]
            print("Rational lower witnesses for the continuous norms")
            print("  Full product at", p["full"]["lower_at"])
            for i, row in enumerate(p["rows"][:8], 1):
                if "cells" in row:
                    print(f"  Row {i} at {row['lower_at']} with {row['cells']} cells checked")
                else:
                    print(
                        f"  Row {i} at {row['lower_at']} from {len(row['candidates'])} candidate(s)"
                    )
            print("Use --json --probes for all probe locations. They need not be exact maxima.")
        print_budget(r)
    if rc == 3:
        print("Search paused. Continue with solve and --resume using the same files.")
    if rc == 4:
        print(
            "The requested guarantee is unproved. The record is valid at the weaker level shown."
        )
        if method in COUNT_MODES and not r["exact_choice"] and r["complete"]:
            print("For a near tie, try a higher --bits value with a new output path.")
        elif method in ("rows", "cyclic"):
            print("If the problem has no radius and at most 256 slots, try --backend prices.")


def main(argv=None):
    cli = argparse.ArgumentParser(
        description=__doc__,
        allow_abbrev=False,
        epilog="Exit 0 means the requested check passed, 2 indicates an error, 3 a valid checkpoint, and 4 a verified result with a weaker guarantee.",
    )
    cli.add_argument("command", choices=("inspect", "solve", "verify"))
    cli.add_argument("input", type=Path, help="input JSON")
    cli.add_argument(
        "output", type=Path, nargs="?", help="certificate path for solve or verify"
    )
    cli.add_argument("--backend", choices=("auto", *METHODS), default="auto")
    cli.add_argument(
        "--search",
        action="store_true",
        help="require a global allocation check, allowing a bounded gap",
    )
    cli.add_argument(
        "--exact",
        action="store_true",
        help="require a proved optimal assignment, implies --search",
    )
    cli.add_argument(
        "--resume", action="store_true", help="verify a solve before continuing or reusing it"
    )
    cli.add_argument(
        "--steps", type=int, help="limit triangle phases, price iterations or polish passes on this invocation"
    )
    cli.add_argument("--interval", action="store_true", help="allow relaxed cuts in prices")
    cli.add_argument(
        "--bits",
        type=int,
        help="log precision for count methods, default 48, minimum when verifying",
    )
    cli.add_argument(
        "--row-limit", type=int, help="maximum row types for the rows method, default 80"
    )
    cli.add_argument(
        "--native", action="store_true", help="verify a native proof with --backend NAME"
    )
    cli.add_argument(
        "--probes",
        action="store_true",
        help="show rational lower witnesses for count methods",
    )
    cli.add_argument("--eta", type=Q, help="total additive error, default 1/40")
    cli.add_argument("--delta", type=Q, help="failure probability, default 1/20")
    cli.add_argument("--tail", type=Q, help="external error reserve, default 0")
    cli.add_argument(
        "--json", action="store_true", help="show the full machine-readable report"
    )
    old = sys.get_int_max_str_digits()
    try:
        if (
            "int_max_str_digits" not in sys._xoptions
            and "PYTHONINTMAXSTRDIGITS" not in os.environ
        ):
            sys.set_int_max_str_digits(16384)
        args = cli.parse_args(argv)
        rc, result = execute(args)
        if args.json:
            print(encode(result))
        else:
            display(result, rc)
        return rc
    except ModuleNotFoundError as exc:
        if exc.name == "numpy":
            cli.error(
                "this generator needs NumPy, see software/requirements.txt and run without -S"
            )
        cli.error(f"{exc}. Use a complete tradeoffs checkout with the sibling study folders.")
    except (
        ArithmeticError,
        AttributeError,
        ImportError,
        LookupError,
        OSError,
        RuntimeError,
        TypeError,
        ValueError,
    ) as exc:
        if "integer string conversion" in str(exc):
            cli.error(
                f"an integer exceeds the {sys.get_int_max_str_digits():,}-digit decimal conversion limit"
            )
        cli.error(f"{type(exc).__name__} {exc}")
    finally:
        sys.set_int_max_str_digits(old)


if __name__ == "__main__":
    raise SystemExit(main())
