"""Rebuild the case split and verify one certificate for every surviving case."""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import angles
import branches
import coverage
import free
import integer
import lift
import rays
import sectors
import sieve
from pauli import check


def digest(x):
    return hashlib.sha256(x).hexdigest()


def encode(x):
    return (json.dumps(x, sort_keys=True, separators=(",", ":")) + "\n").encode()


def version():
    names = [
        "angles.py",
        "branches.py",
        "cells.py",
        "coverage.py",
        "cover.cpp",
        "engine.cpp",
        "frame.py",
        "free.py",
        "integer.py",
        "lift.py",
        "pauli.py",
        "plan.txt",
        "proof.cpp",
        "rays.py",
        "roots.cpp",
        "run.py",
        "sectors.py",
        "sieve.py",
        "spaces.txt",
    ]
    return digest(encode({name: digest((HERE / name).read_bytes()) for name in names}))


def build(temp):
    cc = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-ftrapv", "-Wall", "-Wextra"]
    for name in ("roots", "cover"):
        subprocess.run([*cc, HERE / (name + ".cpp"), "-o", temp / name], check=True)
    shared = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    engine = temp / "engine.so"
    subprocess.run(
        [*cc, "-fPIC", shared, HERE / "engine.cpp", HERE / "proof.cpp", "-o", engine], check=True
    )
    integer.start(engine)
    integer.controls()
    return coverage.run(temp / "roots", temp / "cover")


def method(k, j, L):
    if len(L) >= 2:
        return "planes"
    if k in (20, 67, 87) or (k == 11 and L):
        return "sectors"
    if k in (10, 72):
        return "free"
    if k in (18, 19, 73, 76, 78, 82, 83, 86, 96, 97, 117, 127, 128):
        return "angles"
    if (k, j) in ((35, 0), (36, 0), (88, 0)):
        return "dynamic"
    if (k, j) in ((125, 1), (126, 1)):
        return "reduce"
    if (k, j) in ((89, 0), (5, 0), (80, 0), (109, 1), (110, 1)):
        return "double"
    return "split"


def jobs(k, plan, rows):
    """Plans choose which necessary conditions to try. No decisions are read from them."""
    if plan != "divide":
        check(plan in ("direct", "refined"), "plan")
        yield plan, (), sieve.join(rows)
    else:
        for j, (L, y) in enumerate(branches.divide(rows)):
            yield method(k, j, L), L, y


def branch(k, how, L, y):
    if how == "planes":
        return rays.run(y, L)
    if how == "sectors":
        return sectors.run(k, y, L)
    if how == "angles":
        check(not L and y.t >= 0, "product branch")
        choices = list(branches.complete_choices(y))
        check(choices, "nonempty product choices")
        return [angles.run(z) for z in choices]
    if how == "free":
        check(not L and y.t == -1, "free branch")
        return [free.run(y, z) for z in range(4)]
    return lift.run(y, L, how)


def evaluate(k, mode, rows):
    integer.ledger.clear()
    cases = []
    for how, L, y in jobs(k, mode, rows):
        cases.append([how, [list(v) for v in L], branch(k, how, L, y)])
    return [k, list(rows[0].key), rows[0].t, mode, len(rows), cases, list(integer.ledger)]


def single(k, plan, rows, src, cache):
    sig = digest(encode([src, k, plan, [sieve.record(y) for y in rows]]))
    if cache:
        path = cache / (str(k) + ".json")
        if path.exists():
            raw = path.read_bytes()
            v, result, stamp = json.loads(raw)
            check(
                v == sig and digest(encode([v, result])) == stamp and result[0] == k,
                ("stale or damaged checkpoint", path),
            )
            return result, True
    result = evaluate(k, plan, rows)
    if cache:
        raw = encode([sig, result, digest(encode([sig, result]))])
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as f:
            f.write(raw)
        os.replace(f.name, path)
        check(path.read_bytes() == raw, "checkpoint write")
    return result, False


def totals(records):
    tags = Counter()
    nsys = 0
    for k, key, t, mode, num, jobs, ledger in records:
        tags["groups"] += 1
        tags["patterns"] += num
        if not jobs:
            tags["no branch"] += 1
        for how, L, r in jobs:
            tags[how if how != "planes" else r[0]] += 1
            if how in ("angles", "free"):
                tags[how + " orientations"] += len(r)
        nsys += len(ledger)
    tags["integer systems"] = nsys
    return dict(sorted(tags.items()))


def run(options, temp):
    src = version()
    print("Computational sources", src, flush=True)
    cover = build(temp)
    print("Graph orbits, maps and geometry", cover, flush=True)
    plan = (HERE / "plan.txt").read_text().splitlines()
    allrows = list(sieve.groups())
    check(len(plan) == len(allrows) == 129 and sum(map(len, allrows)) == 770, "sieve counts")
    check(len({r[0].key for r in allrows}) == 65, "remaining check spaces")
    cache = options.resume
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
    selected = set(range(129)) if options.groups is None else set(options.groups)
    check(selected and selected <= set(range(129)), "group indices")
    records = []
    for k, (line, rows) in enumerate(zip(plan, allrows, strict=True)):
        i, g, a, b, t, mode = line.split()
        check(list(map(int, (i, g, a, b, t))) == [k, *rows[0].key, rows[0].t], "routing labels")
        if k not in selected:
            continue
        result, saved = single(k, mode, rows, src, cache)
        records.append(result)
        print(
            k, mode, "cached" if saved else "verified", len(result[5]), len(result[6]), flush=True
        )
    check(src == version(), "sources changed")
    if len(records) == 129:
        print("Complete case analysis", totals(records))
    else:
        print("Selected groups only", totals(records))
    outcome = encode([cover, records])
    if options.report:
        with options.report.open("xb") as f:
            f.write(outcome)
        check(options.report.read_bytes() == outcome, "report readback")
    print("Record SHA256", digest(outcome))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume", type=Path, help="reuse matching trusted local checkpoints")
    parser.add_argument(
        "--groups", type=int, nargs="+", help="restrict to these zero-based group numbers"
    )
    parser.add_argument("--report", type=Path, help="save a new compact record")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        run(args, Path(temp))


if __name__ == "__main__":
    main()
