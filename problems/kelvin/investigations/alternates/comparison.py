"""Outward comparisons of the archived exact intervals. Replay check.py first."""

import json
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")

ROOT = Path(__file__).resolve().parent


def load(path):
    rows = {}
    for line in path.read_text().splitlines():
        if not line.startswith("result "):
            continue
        r = json.loads(line[7:])
        name = r["name"].split(".")[0]
        assert name not in rows and r["area"][0] < r["area"][1]
        rows[name] = r
    return rows


def main():
    records = load(ROOT / "areas.txt")
    search = json.loads((ROOT / "search.json").read_text())
    assert (
        set(records)
        == set(search) - {"square"}
        == {"base", "sparse", "stripe", "dense", "turned", "align", "shift"}
    )
    unit = 10**15
    for name, r in records.items():
        a, b = r["area"]
        assert a > 528833 * 10**10
        assert r["cells"] % 97 == 0
        k = r["cells"] // 97
        assert r["types"] == {"12": 33 * k, "14": 50 * k, "15": 14 * k}
        v = search[name]
        assert F(a, unit) <= F(str(v["full area"])) <= F(b, unit)
        assert v["full volume error"] < 2e-12 and v["last residual"] < 2e-10
        print(name, "cells", r["cells"], "area x 10^15", a, b)
    assert records["align"]["pairs"] == records["shift"]["pairs"]
    assert records["sparse"]["pairs"] == {k: 3 * v for k, v in records["base"]["pairs"].items()}
    gap = lambda a, b: [a[0] - b[1], a[1] - b[0]]
    area = lambda k: records[k]["area"]
    for a, b in [("sparse", "base"), ("shift", "align")]:
        u, v = gap(area(a), area(b))
        assert u > 0
        print(a, "minus", b, "mean x 10^15", u, v)
    for k in ("12", "14", "15"):
        u, v = gap(records["shift"]["by_type"][k], records["align"]["by_type"][k])
        assert u > 0 if k != "14" else v < 0
        print("shift minus align total for degree", k, "x 10^15", u, v)
    # A constant plus the densities of turned centres and of their
    # nearest-neighbour pairs is fitted at base, sparse and turned.
    for mode, q, D in [
        ("stripe", 6, dict(sparse=6, turned=1, base=-1)),
        ("dense", 3, dict(sparse=3, turned=1, base=-1)),
        ("align", 4, dict(sparse=3, base=1)),
        ("shift", 4, dict(sparse=3, base=1)),
    ]:
        low, high = [sum(v * area(k)[i ^ (v < 0)] for k, v in D.items()) for i in (0, 1)]
        x, y = gap([v * q for v in area(mode)], [low, high])
        assert x > 0 or y < 0
        print(mode, "residual x 10^15", x // q, -(-y // q))


if __name__ == "__main__":
    main()
