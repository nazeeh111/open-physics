"""Run or verify two baseline solvers on the exact same root lists."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from io import StringIO
from csv import DictWriter
from math import ceil
from subprocess import run
import json
import sys

from ratio_bench import number, temperature
from ratio_check import evaluate, read, require, rows, verify


def command(args):
    p = run([sys.executable, "-BSO", *map(str, args)], text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(f"{args[0]} exited {p.returncode}\n{p.stderr[-600:]}\n{p.stdout[-300:]}")
    return p.stdout


def table(root, study, dest, build=False):
    sys.path.insert(0, str(root/"software"))
    import lift_check
    from lift_compare import coefficients
    factor = root/"tradeoffs/factor/factor.py"
    if build:
        dest.mkdir(exist_ok=True, parents=True)
    log = []
    for m in (7, 15, 31, 63):
        case = f"pair-{m}"
        src = study/(case+".json")
        doc = read(src)
        require(doc == temperature(m), "wrong benchmark input")
        cert = study/(case+".proof.json")
        split = verify(doc, read(cert))
        require(split["exact"], "optimality required")
        optimum = split["upper_squared"]
        job = {"k":2, "q":m, "quadratics":doc["types"]}
        base = dest/(case+".json")
        if build and not base.exists():
            with base.open("x", encoding="utf-8") as f:
                f.write(json.dumps(job, separators=(",", ":"))+"\n")
        require(job == read(base), "factor input mismatch")
        polished = dest/(case+".polish.json")
        if build and not polished.exists():
            command([factor, "solve", base, polished, "--backend", "polish", "--bits", "40"])
        verified = json.loads(command([factor, "verify", base, polished, "--json"]))
        z = rows(doc)
        rec = read(polished)
        require(rec["backend"] == "polish" and rec["input"] == job and verified["bits"] == 40 and
                verified["stage"] == verified["stages"] == 2, "unfinished polish")
        slots = rec["certificate"]["slots"]
        require(len(slots) == 2 and all(times == 1 for times, _ in slots) and
                all(sum(slot) == m for _, slot in slots) and
                all(u+v == 1 for u,v in zip(slots[0][1], slots[1][1], strict=True)), "polish rows")
        cost = evaluate(z, slots[0][1])
        require(cost >= optimum, "polish beats optimum")
        path = dest/(case+".lift.json")
        if build:
            from lift_split import run as lift
            used = read(path)["rounds"] if path.exists() else 0
            lift(src, path, bits=40, steps=max(0, 8-used), resume=path.exists())
        old = read(path)
        result = lift_check.verify(doc, old)
        require(old["bits"] == 40 and (old["rounds"] == 8 or result["optimal"]), "cut budget")
        direct = evaluate(z, old["row"])
        require(result["lo"] <= optimum <= direct <= result["hi"], "cut comparison")
        require(not result["optimal"] or direct == optimum, "cut optimality flag")
        joined = None
        if m <= 15:
            raw = dest/(case+".power.json")
            poly = coefficients(doc["types"])
            if build and not raw.exists():
                with raw.open("x", encoding="utf-8") as f:
                    f.write(json.dumps(poly,separators=(",",":"))+"\n")
            require(read(raw) == poly, "expanded response mismatch")
            joined = dest/(case+".join.json")
            if build and not joined.exists():
                command([root/"software/join.py", raw, joined, "--accuracy","72","--bits","200",
                         "--gap","52","--sample","256","--steps","8"])
            output = command([root/"software/join_check.py", joined, "--input",raw,
                              "--complete","--winner"])
            result_join = dict(line.split(" ",1) for line in output.strip().splitlines())
            lo, hi = map(Q, result_join["optimal_squared"].split())
            require(lo <= optimum <= hi and result_join["winner_proved"]=="True",
                    "incompatible optimum")
        log.append({"m":m, "optimum_lo":number(optimum,root=True),
                    "optimum_hi":number(optimum,root=True,up=True),
                    "optimum_trials":ceil(73780*optimum**2),
                    "polish_lo":number(cost,root=True),"polish_hi":number(cost,root=True,up=True),
                    "polish_status":verified["status"],"polish_minimizer":cost == optimum,
                    "polish_trials":ceil(73780*cost**2),
                    "lift_lo":number(direct,root=True),"lift_hi":number(direct,root=True,up=True),
                    "lift_minimizer":direct==optimum,"lift_proved":result["optimal"],
                    "lift_steps":old["rounds"],"lift_trials":ceil(73780*direct**2),
                    "ratio_bytes":cert.stat().st_size,"polish_bytes":polished.stat().st_size,
                    "lift_bytes":path.stat().st_size,
                    "join_bytes":joined.stat().st_size if joined else "",
                    "join_cuts":result_join["cuts"] if joined else "",
                    "join_proved":result_join["winner_proved"] if joined else ""})
        print(m, log[-1]["polish_trials"], log[-1]["lift_trials"], flush=True)
    buf = StringIO()
    w = DictWriter(buf, fieldnames=list(log[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(log)
    file = dest/"comparison.csv"
    if build and not file.exists():
        with file.open("x", encoding="utf-8", newline="") as f:
            f.write(buf.getvalue())
    require(file.read_bytes()==buf.getvalue().encode(), "comparison mismatch")


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("study", type=Path)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--build", action="store_true")
    args=parser.parse_args()
    table(args.root.resolve(), args.study, args.dest, args.build)
