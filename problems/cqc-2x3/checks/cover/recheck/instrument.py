"""A second encoding of the rectangular certificates for a Clang UBSan run.

This runs the same C++ mathematics as the archive. Use verify.py --replay to
establish the Gram identities, the domain coverage, and the other proofs.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent.parent


def check(b, s):
    if not b:
        raise ValueError(s)


def single(p):
    def only(a):
        t = dict(a)
        check(len(t) == len(a), "duplicate key")
        return t

    return json.loads(gzip.decompress(p.read_bytes()), object_pairs_hook=only)


def values(k, d):
    check(d["id"] == k, k)
    check(len(d["coefficients"]) == (29 if k[0] == "B" else 23), k)
    check(len(d["bounds"]) == (3 if k[0] == "B" else 1), k)
    v = d["bounds"] + [d["common"]] + d["coefficients"]
    check(all(type(i) is int and abs(i) < 2**63 for i in v), k)
    return " ".join(map(str, [k] + v))


def groups():
    atoms = {p.stem: values(p.stem, single(p)) for p in (D / "grams").glob("*.gz")}
    check(len(atoms) == 77, "witness count")
    used = set()
    boxes = set()
    result = []
    for path in sorted((D / "tiles").glob("*.gz")):
        d = single(path)
        k = path.stem
        check(d["kind"] == k[0], k)
        bank = d["atoms"]
        used.update(bank)
        check(len(set(bank)) == len(bank) and all(a[0] == k[0] for a in bank), k)
        start = [k[0], str(len(bank)), *(atoms[a] for a in bank)]
        n = {"B": 54, "U": 47, "T": 24}[k[0]] + len(bank) * (2 if k[0] == "B" else 3)
        rows = d["rectangles"]
        for p in range(0, len(rows), 6):
            mini = rows[p : p + 6]
            v = start + [str(len(mini))]
            tags = []
            for i, (b, c) in enumerate(mini, p + 1):
                name = f"{k}_{i:03}"
                tags.append(name)
                check(len(b) == 4 and len(c) == 4 and tuple(b) not in boxes, name)
                boxes.add(tuple(b))
                check(
                    all(
                        len(column) == n
                        and all(type(q) is int and abs(q) < 2**63 for q in column)
                        for column in c
                    ),
                    name,
                )
                v.append(name + " " + " ".join(map(str, b)))
                v.extend(" ".join(map(str, column)) for column in c)
            weight = max(b[1] ** 2 + b[3] ** 2 for b, c in mini)
            result.append((weight, tags, ("\n".join(v) + "\n").encode()))
    check(set(atoms) == used and len(boxes) == 1753, "join")
    return result


def test(exe, tags, package):
    proc = subprocess.run([str(exe)], input=package, capture_output=True)
    check(
        proc.returncode == 0 and not proc.stderr,
        (tags, proc.returncode, proc.stderr[:300]),
    )
    raw = proc.stdout.decode()
    got = raw.splitlines()
    check(len(got) == len(tags), tags)
    leaves = visits = 0
    for tag, line in zip(tags, got):
        name, t, n, m, v = line.split()
        check(
            name == tag
            and int(t) > 0
            and int(n) == 2 * int(t) - 1
            and 0 <= int(m) <= 9
            and int(v) > 0,
            line,
        )
        leaves += int(t)
        visits += int(v)

    return tags[0], len(tags), leaves, visits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    parser.add_argument(
        "--sample", action="store_true", help="only one batch per family"
    )
    args = parser.parse_args()
    subprocess.run([sys.executable, "-IBu", str(D / "verify.py")], check=True)
    jobs = groups()
    jobs.sort(key=lambda q: (q[1][0][0] != "B", -q[0], q[1][0]))
    check(len({r[1][0] for r in jobs}) == len(jobs) == 301, "batch labels")
    if args.sample:
        jobs = [
            min((r for r in jobs if r[1][0][0] == k), key=lambda r: (len(r[1]), r[0]))
            for k in "BUT"
        ]
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "instrumented"
        subprocess.run(
            [
                os.environ.get("CXX", "clang++"),
                "-std=c++20",
                "-O2",
                "-fno-fast-math",
                "-fsanitize=undefined",
                "-fsanitize-trap=all",
                "-o",
                str(exe),
                str(D / "cover.cpp"),
            ],
            check=True,
        )
        totals = {k: Counter() for k in "BUT"}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [pool.submit(test, exe, t, p) for _, t, p in jobs]
            for i, work in enumerate(as_completed(tasks), 1):
                tag, n, l, v = work.result()
                totals[tag[0]].update(count=n, leaves=l, visits=v)
                print(
                    i,
                    tag,
                    n,
                    l,
                    v,
                    "completed",
                    sum(t["count"] for t in totals.values()),
                    flush=True,
                )
    if args.sample:
        print("Sample only", json.dumps(totals, sort_keys=True))
    else:
        check(
            {k: u["count"] for k, u in totals.items()}
            == {"B": 992, "U": 481, "T": 280},
            "total",
        )
        print("Instrumented pass totals", json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
