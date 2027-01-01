"""Shared rational inputs for the two existing proof readers."""

import os
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = Path(os.environ.get("PQSP_PROJECT", HERE.parents[2])).resolve()
FACTOR = PROJECT / "tradeoffs/factor"
if not (FACTOR / "factor.py").is_file() or not (PROJECT / "software/lift_check.py").is_file():
    raise SystemExit(
        "Run in a full checkout or set PQSP_PROJECT to the parallel-qsp directory."
    )
sys.path.insert(0, str(FACTOR))

import factor

sys.path.append(str(PROJECT / "software"))

import lift_check as lc
from lift_check import need

PARAMS = F(1, 100), F(1, 20), F(0)


def sites(doc):
    z = lc.parse(doc)
    n = sum(c for _, _, c in z)
    data = {"k": 2, "q": (n + 1) // 2, "quadratics": doc["types"]}
    pool = factor.inventory(data)
    need(tuple((a, h, c) for (a, h), c in pool.items()) == z, "different root order")
    return z, data, pool


def convert(path, balanced=True):
    source = lc.read(path)
    need(source["k"] == 2 and not {"degrees", "radius"}.intersection(source), "restrictions")
    pool = factor.inventory(source)
    z = [[str(a), str(h), c] for (a, h), c in pool.items()]
    if balanced:
        need(source["q"] == (sum(pool.values()) + 1) // 2, "different degree cap")
    return {"k": 2, "types": z}


def skew(m, odd=False):
    """A smaller positive root obscures the quota for the strongest root."""
    need(m >= 3, "m >= 3")
    r = 1 + F(1, 8 * m)
    types = []
    for w, n in ((-2, m - 1 + int(odd)), (-1, m - 1), (1, 1)):
        a = (r**w - 1) / (r**w + 1)
        types.append([str(a), 0, n])
    types.append(["1/3", 0, 1])
    return {"k": 2, "types": types}


def lattice(c):
    """Every m-subset has odd weight but no strict one-quota lower bound."""
    need(c >= 1 and c % 2 == 1, "positive odd multiplicity")
    r = F(9, 8)
    types = []
    for w in (-5, -3, -1, 1, 3, 5):
        types.append([str((r**w - 1) / (r**w + 1)), 0, c])
    return {"k": 2, "types": types}


def cases():
    from lift_bench import fixtures

    for name, m, drift in fixtures():
        path = PROJECT / "lift/heat" / f"{name}.json"
        yield name, lc.read(path), 32, F(3, 5), path
    for name in ("cross", "stack", "window", "notch"):
        path = PROJECT / "lift/other" / f"{name}.json"
        yield name, lc.read(path), 32, F(1, 2), path
    for name in ("discrepancy", "repeated"):
        path = PROJECT / "profiles" / f"{name}.types.json"
        source = lc.read(PROJECT / "profiles" / f"{name}.json")
        need(source["k"] == 2, "earlier number of slots")
        yield name, {"k": 2, "types": lc.read(path)}, 32, F(1, 2), None
    for t in (32, 96):
        yield f"near-{t}", convert(FACTOR / "examples/near.json"), t, F(1, 2), None
    data = convert(FACTOR / "examples/slack.json", balanced=False)
    yield "balanced-6", data, 32, F(1, 2), None
    for m in (7, 63, 1023):
        yield f"skew-{m}", skew(m), 32, F(1, 2), None
    for m in (7, 63, 1023):
        yield f"odd-{m}", skew(m, True), 32, F(1, 2), None
    for c in (1, 17):
        yield f"lattice-{c}", lattice(c), 32, F(1, 2), None
    yield "purity", convert(FACTOR / "polish/purity.json"), 32, F(1, 2), None


def mate(z, a):
    return tuple(n - v for (_, _, n), v in zip(z, a, strict=True))


def orientation(z, slots):
    """A two-row plan in the existing lift reader's canonical degree order."""
    rows = [tuple(row) for times, row in slots for _ in range(times)]
    need(len(rows) == 2 and mate(z, rows[0]) == rows[1], "different allocations")
    return min(rows, key=lambda row: (sum(row), row))


def same(z, a, b):
    return tuple(a) in (tuple(b), mate(z, b))
