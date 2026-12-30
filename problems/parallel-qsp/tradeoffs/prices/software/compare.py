"""Replay paired tree certificates or regenerate with the earlier box solver.

Default replay has no external dependency. See the paper README for
how to point --source at an open-physics/problems/parallel-qsp/software
checkout to verify inputs and run the original programs as well.
"""

import argparse
import ast
import csv
import hashlib
import io
import subprocess
import sys
from fractions import Fraction as Q
from itertools import product
from math import comb, floor
from pathlib import Path
from tempfile import NamedTemporaryFile
from unittest.mock import patch

from boxes_check import Reader
from boxes_check import verify as check_box
from examples import inputs
from peak import Peak
from price_check import dump, need, read, verify
from price_solve import Search
from study_files import write_once

CASES = Path(__file__).resolve().parent.parent / "cases"
BITS, LIMIT = 48, 128
ADDED = {
    "real-04": (4, False, 1),
    "real-12": (12, False, 1),
    "complex-12": (12, True, 4),
    "real-24": (24, False, 1),
}


def instances(source):
    """Use all earlier inputs. Preserve the order in each control."""
    controls = read(CASES / "controls.json")
    if source:
        table = source.parent / "countcuts"
        with (table / "proofs.csv").open(encoding="utf-8") as stream:
            source_cases = {
                a["case"]: [
                    int(a["D"]),
                    int(a["first_columns"]),
                    read(table / (a["case"] + ".types.json")),
                ]
                for a in csv.DictReader(stream)
            }
        need(dump(source_cases) == dump(controls), "different previous corpus")
    need(len(controls) == 13, "control set")
    for name, set_args in ADDED.items():
        raw = inputs(*set_args)["sites"]
        sites = [raw[i] for i in (1, 2, 0, 3)]
        types = [
            [row[0], str(Q(row[1]) ** 2) if len(row) == 3 else 0, row[-1]] for row in sites
        ]
        n = 10 ** set_args[0]
        need(sum(x[-1] for x in types) == n, "degree")
        yield name, types, n
    for name, (n, count, types) in controls.items():
        m = [t[-1] for t in types]
        need(sum(m) == n and columns(m) == count, "control dimensions")
        yield name, types, n


def run(path, *args):
    result = subprocess.run(
        [sys.executable, "-B", str(path), *map(str, args)], capture_output=True, text=True
    )
    if result.returncode:
        raise ValueError(f"{path.name} failed\n{result.stderr}")
    return result.stdout


def original(source, types, doc, scratch):
    """Invoke the original box solver when doc=None, or replay the supplied proof."""
    with NamedTemporaryFile(dir=scratch) as f:
        f.write(dump(types).encode())
        f.flush()
        if doc is not None:
            with NamedTemporaryFile(dir=scratch) as g:
                g.write(dump(doc).encode())
                g.flush()
                out = run(
                    source / "countcuts_check.py",
                    f.name,
                    g.name,
                    "--gap",
                    BITS,
                    "--complete",
                    "--winner",
                )
                name, n, result = out.strip().split(maxsplit=2)
                need(name == "unvisited" and n == "0", "original replay")
                return ast.literal_eval(result) | {"frontier": []}
        path = Path(f.name + ".json")
        need(not path.exists(), "temporary name in use")
        try:
            run(source / "countcuts.py", f.name, path, "--gap", BITS, "--steps", LIMIT)
            return read(path)
        finally:
            path.unlink(missing_ok=True)


def measured(cls, name, check, *args, **kw):
    fun = getattr(cls, name)
    vectors = set()

    def counted(self, u):
        vectors.add(tuple(u))
        return fun(self, u)

    with patch.object(cls, name, counted):
        result = check(*args, **kw)
    return result, len(vectors)


def stats(box, price):
    rows = []
    for doc in (box, price):
        canonical = dump(doc).encode("utf-8")
        rows.append((len(canonical), hashlib.sha256(canonical).hexdigest()))
    return rows


def columns(m):
    """Inclusion-exclusion for first-slot counts of sum floor(n/2), before symmetries."""
    r = len(m)
    q = sum(m) // 2
    return sum(
        (-1) ** sum(bits) * comb(t + r - 1, r - 1)
        for bits in product((0, 1), repeat=r)
        if (t := q - sum(b * (a + 1) for a, b in zip(m, bits))) >= 0
    )


def enclosing_log2(terms=100):
    """Rational enclosure of ln(2) from twice the atanh(1/3) series."""
    partial = sum(Q(2, i * 3**i) for i in range(1, 2 * terms, 2))
    i = 2 * terms + 1
    return partial, partial + Q(9, 4 * i * 3**i)


def fixed(n, places):
    base = 10**places
    return f"{n // base}.{n % base:0{places}d}"


def show(bounds, places=18):
    lo, hi = bounds
    return [
        fixed(floor(lo * 10**places), places),
        fixed(-floor(-hi * 10**places), places),
    ]


def agree(box, price):
    # Use the *upper* rational bound for ln(2) on the lower endpoint of
    # the first comparison, and the lower bound on the upper endpoint.
    l, h = enclosing_log2()
    a, b = [Q(x, 2 ** (box["precision"] + 1)) for x in box["log2_squared"]]
    p = price["log_K"]
    u, v = [Q(x, 2 ** p["denominator_power"]) for x in p["minimum"]]
    need(
        0 <= a <= b and 0 <= u <= v and a * h <= v and u <= b * l,
        "intervals do not provably overlap",
    )
    need(2 * (b - a) <= Q(1, 2**BITS) and v - u <= Q(1, 2**BITS), "missed tolerance")
    nearest = {floor(x * 10**12 + Q(1, 2)) for x in (a * l, b * h, u, v)}
    need(len(nearest) == 1, "wrong decimal agreement")
    return {
        "boxes_lnK": show((a * l, b * h)),
        "price_lnK": show((u, v)),
        "rounded_lnK": fixed(nearest.pop(), 12),
    }


def checked(path, source, make, scratch):
    data = {} if make and not path.exists() else read(path)
    rows = []
    for name, types, n in instances(source):
        degrees = [n // 2, n - n // 2]
        inp = {"k": 2, "q": degrees[1], "degrees": degrees, "quadratics": types}
        if make and name not in data and (scratch / (name + ".json")).exists():
            data[name] = read(scratch / (name + ".json"))
        if name not in data and make:
            print(f"Building {name}", flush=True)
            box = original(source, types, None, scratch)
            proof = Search(inp, BITS).run(LIMIT)
            data[name] = {"box": box, "price": proof}
        box = data[name]["box"]
        proof = data[name]["price"]
        need(not proof["interval"] and proof["bits"] == BITS, "solver settings")
        a, an = measured(
            Reader, "enclose", check_box, box, types, BITS, complete=True, winner=True
        )
        b, bn = measured(Peak, "row", verify, inp, proof, complete=True, exact=True, bits=BITS)
        if source:
            other = original(source, types, box, scratch)
            need(dump(a) == dump(other), "original checker disagrees")
        m = [x[-1] for x in types]
        both = [list(box["best"]), [h - v for h, v in zip(m, box["best"], strict=True)]]
        logs = agree(a, b)
        (ab, ah), (bb, bh) = stats(box, proof)
        row = dict(
            case=name,
            degree=n,
            first_columns=columns(m),
            same_up_to_order=sorted(both) == sorted(b["rows"]),
            log_K=logs["rounded_lnK"],
            box_records=a["actions"],
            price_records=sum(b["nodes"].values()),
            box_norm_rows=an,
            price_norm_rows=bn,
            box_bytes=ab,
            price_bytes=bb,
            box_sha256=ah,
            price_sha256=bh,
        )
        rows.append(row)
        print(
            name,
            row["log_K"],
            row["same_up_to_order"],
            a["actions"],
            row["price_records"],
            an,
            bn,
            ab,
            bb,
            flush=True,
        )
        if make:
            write_once(scratch / (name + ".json"), dump(data[name]))
    need(sorted(data) == sorted(r["case"] for r in rows), "unexpected benchmark set")
    if make:
        write_once(path, dump(data))
    stream = io.StringIO()
    w = csv.DictWriter(stream, list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    summary = path.with_suffix(".csv")
    if make:
        write_once(summary, stream.getvalue())
    need(summary.read_bytes() == stream.getvalue().encode("utf-8"), "summary mismatch")
    print("All paired reports and hashes verified.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, help="original software directory")
    cli.add_argument("--make", type=Path, help="write or resume a new suite in this directory")
    cli.add_argument("--cases", type=Path, default=CASES, help="replay explicit directory")
    a = cli.parse_args()
    if a.make:
        if not a.source:
            cli.error("--make requires --source")
        a.make.mkdir(exist_ok=True)
        need(not a.make.is_symlink(), "use a regular directory")
    folder = a.make or a.cases
    checked(folder / "matched.json", a.source, a.make is not None, a.make)


if __name__ == "__main__":
    main()
