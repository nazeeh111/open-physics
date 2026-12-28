"""Run the graph, coefficient and cubic checks with a local C++17 compiler."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUDIT = HERE.parent / "audit"
sys.path[:0] = [str(HERE), str(AUDIT)]
import finish
from algebra import check


def pack(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode(
        "ascii"
    )


def digest(b):
    return hashlib.sha256(b).hexdigest()


def version(audit):
    dirs = [HERE, AUDIT] if audit else [HERE]
    files = [
        (d.name + "/" + p.name, digest(p.read_bytes()))
        for d in dirs
        for p in d.iterdir()
        if p.suffix in (".py", ".cpp", ".hpp", ".txt") and p.name != "bundle.py"
    ]
    return digest(pack([audit, sorted(files)]))


class Checkpoints:
    def __init__(self, directory, stamp):
        self.directory = directory
        self.stamp = stamp
        if directory:
            directory.mkdir(exist_ok=True, parents=True)

    def cached(self, tag, dependency, compute):
        if self.directory is None:
            return compute(), False
        path = self.directory / (tag + ".json")
        sig = digest(pack([self.stamp, tag, dependency]))
        if path.exists():
            old, v, h = json.loads(path.read_bytes())
            check(
                old == sig and digest(pack([sig, v])) == h,
                ("stale or damaged checkpoint", path),
            )
            return v, True
        v = compute()
        raw = pack([sig, v, digest(pack([sig, v]))])
        with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as temp:
            temp.write(raw)
        os.replace(temp.name, path)
        check(path.read_bytes() == raw, "checkpoint readback")
        return v, False


def classify(temp, audit):
    cc = os.environ.get("CXX", "c++")
    flags = ["-std=c++17", "-O3", "-Wall", "-Wextra", "-ftrapv"]
    if audit:
        flags += ["-DAUDIT"]

    def task(name, source):
        exe = temp / name
        subprocess.run(
            [cc, *flags, str(HERE / (name + ".cpp")), "-o", str(exe)], check=True
        )
        p = subprocess.run([str(exe)], input=source, stdout=subprocess.PIPE, check=True)
        return p.stdout

    patterns = task("bases", (HERE / "maps.txt").read_bytes())
    check(len(patterns.splitlines()) == 47577, "graph enumeration")
    tables = task("cases", patterns)
    return [digest(patterns), tables.decode("ascii").splitlines()]


def run(args, temp):
    stamp = version(args.audit)
    cache = Checkpoints(args.resume, stamp)
    print("Source SHA256", stamp, flush=True)
    (graph, lines), saved = cache.cached(
        "list", None, lambda: classify(temp, args.audit)
    )
    check(len(lines) == 106 and len(set(lines)) == 106, "case list")
    print(
        "Supports",
        graph,
        "cases",
        digest(pack(lines)),
        "cached" if saved else "fresh",
        flush=True,
    )
    chosen = (
        sorted(set(args.cases)) if args.cases is not None else list(range(len(lines)))
    )
    check(chosen and min(chosen) >= 0 and max(chosen) < len(lines), "case selection")
    if args.audit:
        from verify_forms import Audit

    checks = Counter()
    results = {}
    for j in chosen:

        def evaluate(j=j):
            audit = Audit() if args.audit else None
            result = finish.verify(lines[j], audit)
            return [result, dict(audit.counts) if audit else {}]

        (record, counts), saved = cache.cached(str(j), lines[j], evaluate)
        results[str(j)] = record
        checks.update(counts)
        print(j, record[0], "cached" if saved else "fresh", flush=True)
    check(stamp == version(args.audit), "input changed")
    summary = finish.totals(list(results.values()))
    print("All cases" if len(results) == 106 else "Selection", summary)
    if args.audit:
        check(
            checks["equations"] == summary.get("equations", 0)
            and checks["witnesses"] == summary.get("witnesses", 0),
            "audit totals",
        )
        print("Independent checks", dict(sorted(checks.items())))
    out = pack([graph, lines, results])
    print("Result SHA256", digest(out))
    if args.report:
        with args.report.open("xb") as f:
            f.write(out)
        check(args.report.read_bytes() == out, "report readback")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--audit",
        action="store_true",
        help="also check modular ranks, physical matrices and witnesses",
    )
    p.add_argument(
        "--resume", type=Path, help="trusted cache directory for this version and mode"
    )
    p.add_argument(
        "--cases", type=int, nargs="+", help="zero-based final cases for a partial run"
    )
    p.add_argument(
        "--report",
        type=Path,
        help="write a new JSON record, never used as a proof input",
    )
    with tempfile.TemporaryDirectory() as tmp:
        run(p.parse_args(), Path(tmp))


if __name__ == "__main__":
    main()
