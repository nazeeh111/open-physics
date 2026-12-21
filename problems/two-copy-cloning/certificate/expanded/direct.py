#!/usr/bin/env python3
"""Independent expansion with physical Pauli phases and finite rotations.

Generate the same 640017 signed coefficients as in base.py. Keep all
axis permutations explicit. For the six large factors form a Gram matrix,
apply the sparse integer combinations on both sides and aggregate the
resulting products by simultaneous relabelling. Requires Clang++ and
Python 3.10+.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory
import gzip
import json

HERE = Path(__file__).resolve().parent
L = run_path(str(HERE / "ledger.py"))
OLD = run_path(str(HERE.parents[1] / "checks/variational_direct.py"))
rowscale, sign = OLD["rowscale"], OLD["sign"]
others, direct_joints = OLD["others"], OLD["direct_joints"]


def lift(desc, spec=None):
    axes = [(0,) + p for p in permutations(range(1, 4))]
    m = defaultdict(Counter)
    center = [(0, 0, 1)]

    def re(k, p, q):
        return 4 * p[k // 4 % 4] + q[k % 4]

    if spec is not None:
        a, b, r, t, c, d = spec
        center = [
            (16 * a + x if x else 0, 16 * b + y if y else 0, sign(x, c) * sign(y, d))
            for x, y in product(range(16), repeat=2)
            if x & r == x and y & t == y
        ]
    for p, q in product(axes, repeat=2):
        if spec is not None and (re(c, p, q) != c or re(d, p, q) != d):
            continue
        for h, ((x, u, v), i, j) in enumerate(desc):
            k = rowscale(p, i) * rowscale(q, j)
            if not k:
                continue

            def move(w, p=p, q=q):
                return tuple((a & 48) + re(a, p, q) for a in w)

            z = m[x, move(u), move(v)]
            z[h] += k
    return center, m


def write_table(c, path):
    with open(path, "w") as f:
        print(len(c["labels"]), c["scale"], file=f)
        for x, y, a, b in c["labels"]:
            print(x, y, len(a), len(b), *a, *b, file=f)
        extra = list(direct_joints(c))
        print(len(c["squares"]) + len(c.get("centers", [])) + len(extra), file=f)
        lists = [(None, d, v) for d, v in c["squares"]] + c.get("centers", [])
        for spec, desc, F in lists:
            center, expanded_rows = lift(desc, spec)
            print(len(expanded_rows), len(F[0]), len(center), len(center), file=f)
            for u in center:
                print(*u, file=f)
            assert len(desc) == len(F) and all(len(r) == len(F[0]) for r in F)
            assert all(type(t) is int and abs(t) < 2**62 for r in F for t in r)
            print(len(F), file=f)
            for r in F:
                print(*r, file=f)
            for (x, a, b), v in expanded_rows.items():
                items = [(i, t) for i, t in v.items() if t]
                print(x, len(a), len(b), *a, *b, len(items),
                      *(l for row in items for l in row), file=f)
        for center, expanded_rows, den in extra:
            print(
                len(expanded_rows),
                len(next(iter(expanded_rows.values()))),
                len(center),
                den,
                file=f,
            )
            for u in center:
                print(*u, file=f)
            print(len(expanded_rows), file=f)
            for v in expanded_rows.values():
                print(*v, file=f)
            for i, (x, a, b) in enumerate(expanded_rows):
                print(x, len(a), len(b), *a, *b, 1, i, 1, file=f)
        ns = others(c)
        print(len(ns), file=f)
        for x, y, w, z in ns:
            print(
                x,
                y,
                1 if z > 0 else -1,
                len(w),
                *(t for p in w for t in p),
                abs(z),
                file=f,
            )


def cost(c):
    total = 0
    for _, _, gates, inputs, factor in c["joint"]:
        for x, j in product(range(4), repeat=2):
            rows = [f for f, (k, z, *_) in zip(factor[len(gates):], inputs, strict=True)
                    if (k, z) == (x, j)]
            total += sum(sum(map(abs, col))**2 for col in zip(*rows, strict=True))
    assert total == L["COST"] and 4*total < c["scale"]**2
    print("Direct variation cost", total, flush=True)


def expand(c, table_only=False):
    with TemporaryDirectory() as folder:
        path = Path(folder) / "table"
        program = Path(folder) / "physical"
        run(["clang++", "-std=c++17", "-ftrapv", "-O3",
             str(HERE / "physical.cpp"), "-o", str(program)], check=True)
        write_table(c, path)
        print("Physical table", path.stat().st_size, sha256(path.read_bytes()).hexdigest(), flush=True)
        if table_only:
            return
        with path.open("rb") as f:
            raw = run([str(program)], stdin=f, stdout=-1, check=True).stdout
    return raw


def main():
    p = ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--table-only", action="store_true",
                   help="build the input table only and print its digest")
    g.add_argument("--from-ledger", action="store_true",
                   help="assume the saved ledger for the finite-rotation check")
    p.add_argument("--python-rotations", action="store_true",
                   help="generate rotation relations in Python")
    a = p.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O")
    blob = (HERE / "factors.json.gz").read_bytes()
    assert sha256(blob).hexdigest() == L["SOURCE"]
    c = json.loads(gzip.decompress(blob))
    cost(c)
    if a.from_ledger:
        print("Conditional replay of the finite rotations.", flush=True)
        raw = L["supplied"]()
    else:
        raw = expand(c, a.table_only)
        if a.table_only:
            return
        assert raw == L["supplied"]()
        print("Independent physical expansion agrees byte for byte.", flush=True)
    L["validate"](raw)
    u = OLD["finish"](c, raw.splitlines(), a.python_rotations)
    assert 4*u < L["B"]
    print("Finite-rotation mass bound before projection", u)


if __name__ == "__main__":
    main()
