"""Generate or check all endpoint allocation examples. Python 3.12, standard library."""

import csv
import math
from argparse import ArgumentParser
from copy import deepcopy
from decimal import ROUND_CEILING
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from random import Random

from strip_check import decimal, dump, load, read, require, verify


def example(k, q, t):
    """The sharp two-site list for a strip depending on t."""
    n = k * q

    def bound(i):
        r = i % k
        return Q(q * r * (k - r), max(i, n - i))

    a = max(range(1, n // 2 + 1), key=bound)
    g = math.gcd(a, n - a)
    l = t ** ((n - a) // g)
    r = t ** (a // g)
    sites = [[str((1 - l) / (1 + l)), 0]] * a + [[str((r - 1) / (1 + r)), 0]] * (n - a)
    e = 2 * bound(a) * (n - a) / g
    require(e.denominator == 1, "integral cost exponent")
    return sites, t ** int(e)


def inputs():
    for k, q, m in (
        (2, 2, 2),
        (4, 2, 2),
        (4, 4, 4),
        (3, 3, 3),
        (5, 3, 5),
        (4, 3, 1),
        (7, 12, 32),
    ):
        sites, minimum = example(k, q, Q(1) + Q(1, m))
        yield f"sharp-{k}-{q}", dict(k=k, q=q, roots=sites), minimum
    for k, q, seed in (
        (2, 5, 373),
        (3, 3, 493),
        (3, 4, 18),
        (5, 2, 53),
        (4, 3, 17),
        (16, 16, 73),
        (24, 25, 40),
    ):
        rng = Random(seed)
        roots = [
            [str(Q(rng.randint(-70, 70), 100)), str(Q(rng.randint(-12, 12), 100))]
            for _ in range(k * q)
        ]
        yield f"mixed-{k}-{q}", dict(k=k, q=q, roots=roots), None
    # The comparison is unchanged by conjugation of any root.
    roots = [
        [str(Q(1 if i % 2 else -1, 2)), (-1) ** (i // 3) * (1 + i % 7)] for i in range(30)
    ]
    yield "vertical", dict(k=5, q=6, roots=roots), None


def negative(problem, record):
    for label in ("identity", "cost", "count", "target", "selection", "strip"):
        old = deepcopy(problem)
        altered = deepcopy(record)
        data = altered["allocations"]["search"]
        if label == "identity":
            data["rows"][0][0] = data["rows"][1][0]
        if label == "cost":
            data["squared"] = "0"
        if label == "count":
            altered["partitions"] += 1
        if label == "target":
            old["roots"][0][1] = 3
        if label == "selection":
            altered["choice"] = "absent"
        if label == "strip":
            old["roots"][0][0] = "3/4"
            altered["problem"] = old
        try:
            verify(old, altered, True)
        except ValueError:
            continue
        raise ArithmeticError("accepted altered " + label)


def create(path, body):
    if not path.exists():
        with path.open("x") as f:
            f.write(body)
    require(path.read_text() == body, "drift in " + path.name)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1] / "cases"
    )
    cli.add_argument("--make", action="store_true")
    args = cli.parse_args()
    folder = args.root
    if args.make:
        folder.mkdir(parents=True, exist_ok=True)
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(
        [
            "case",
            "k",
            "q",
            "partitions",
            "block",
            "stride",
            "reverse_load",
            "mirror",
            "exchange",
            "best",
            "choice",
        ]
    )
    total = 0
    tests = 0
    for name, problem, sharp in inputs():
        k, q = problem["k"], problem["q"]
        read(problem)
        exhaustive = k * q <= 15
        src = folder / (name + ".json")
        dst = folder / (name + ".proof.json")
        if args.make:
            create(src, dump(problem))
            if not dst.exists():
                from strip_solve import solve

                create(dst, dump(solve(problem, exhaustive, 4 if k * q <= 64 else 0)))
        require(dump(load(src)) == dump(problem), name)
        record = load(dst)
        cost = verify(problem, record, exhaustive)
        if sharp is not None:
            require(cost == sharp, "sharp witness")

        def get(key, record=record):
            if key not in record["allocations"]:
                return ""
            return decimal(Q(record["allocations"][key]["squared"]), ROUND_CEILING)

        row = [name, k, q, record.get("partitions", "")] + [
            get(key)
            for key in [
                "block",
                "stride",
                "reverse_load",
                "mirror",
                "exchange",
                record["choice"],
            ]
        ]
        row.append(record["choice"])
        writer.writerow(row)
        print(*row, flush=True)
        tests += 1
        total += record.get("partitions", 0)
        if name == "mixed-3-3":
            negative(problem, record)
    path = folder / "strip.csv"
    if args.make:
        create(path, out.getvalue())
    require(path.read_text() == out.getvalue(), "changed table")
    print("Verified", tests, "inputs and", total, "partitions. Six alterations rejected.")


if __name__ == "__main__":
    main()
