"""Generate the numerical study atomically. Completed files survive interruption."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
from instances import cases
from poly import read, save, require
from run import generate
import check

HERE = Path(__file__).resolve().parent
RESULTS = HERE.parent/"results"


def stamp():
    names = ["assign", "compare", "direct", "instances", "outcomes", "poly", "roots", "run"]
    return hashlib.sha256(b"".join((HERE/(n+".py")).read_bytes() for n in names)).hexdigest()


def one(root, name, method, data, exhaustive, rerun):
    path = root/name
    path.mkdir(parents=True, exist_ok=True)
    target = path/"input.json"
    if not target.exists():
        save(target, data)
    saved = check.load(target)
    require(saved == json.loads(json.dumps(data, default=str)), "target changed, choose new --output")
    proof = path/(method+".json")
    tag = dict(stamp=stamp(), method=method, bits=24, exhaustive=exhaustive)
    if proof.exists() and not rerun:
        code = check.load(proof)
        require(code.get("generation") == tag, f"review and --rerun {name} after generator change")
        action = "verified"
    else:
        code = generate(data, method, 24, exhaustive)
        code["generation"] = tag
        check.verify(saved, code)
        save(proof, code)
        action = "created"
    result = check.verify(saved, check.load(proof))
    return action, result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=RESULTS)
    ap.add_argument("--case", action="append")
    ap.add_argument("--method", action="append")
    ap.add_argument("--rerun", action="store_true")
    args = ap.parse_args()
    problems = cases()
    selection = args.case or list(problems)
    failed, total = [], 0
    for name in selection:
        data, methods, exhaustive, _ = problems[name]
        for method in methods:
            if args.method and method not in args.method:
                continue
            total += 1
            start = time.monotonic()
            try:
                action, r = one(args.output, name, method, data, exhaustive, args.rerun)
                print(action, name, method, f"{float(r['amplitude'][1]):.10g}",
                      f"{time.monotonic()-start:.2f}s", flush=True)
            except Exception as exc:
                print("FAILED", name, method, repr(exc), flush=True)
                failed.append([name, method])
    require(total > 0, "nothing selected")
    print("finished", total, "failed", failed, flush=True)
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
