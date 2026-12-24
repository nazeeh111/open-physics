"""Tests on latitude variations, including the angular moment penalties."""

import json
import os
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
UNIT = 10**18
LEVEL = F(36280087644741, 52428800000000)
THRESHOLDS = (
    (18000, 62000, 18500),
    (62000, 70000, 19500),
    (70000, 74000, 20400),
    (74000, 78000, 20900),
    (78000, 82000, 21600),
    (82000, 86000, 22600),
    (86000, 90000, 23500),
    (90000, 100000, 24500),
    (100000, 154500, 0),
)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check_integers(x):
    if isinstance(x, dict):
        for v in x.values():
            check_integers(v)
    elif isinstance(x, list):
        for v in x:
            check_integers(v)
    else:
        require(type(x) is int, "data must be integers")


def shape(v, *dims):
    if not dims:
        return type(v) is int
    return (
        isinstance(v, list)
        and len(v) == dims[0]
        and all(shape(t, *dims[1:]) for t in v)
    )


def validate(data, start, finish):
    nodes, laws, tree = (data[k] for k in ("nodes", "certificates", "controls"))
    require(
        nodes[0] == start
        and nodes[-1] == finish
        and len(nodes) == len(laws) == 1 + len(tree),
        "endpoints",
    )
    require(all(s < t for s, t in pairwise(nodes)), "increasing nodes")
    require(F(1, 2) - F(154500, 10**6) == F(691, 2000), "polygon endpoint")
    n = 11
    for h, k in zip(nodes, laws, strict=True):
        q = k["period"]
        require(k["lagrange"] >= 0 and k["center"] > 0, "tangent data")
        if start == 100000:
            require(k["lagrange"] == 0, "upper region")

        require(q in (36, 72), "period")
        require(
            k["knots"] == laws[0]["knots"] and shape(k["knots"], n - 1),
            "common radial functions",
        )
        require(
            k["knots"][0] == 0
            and k["knots"][-1] == UNIT
            and all(x < y for x, y in pairwise(k["knots"])),
            "partition",
        )
        for name in ("price", "gamma", "weights", "ceiling"):
            require(shape(k[name], n), ("shape", name))
        require(
            k["price"][0] == 0 and k["tax"] > 0 and min(k["weights"]) > 0,
            "scalar signs",
        )
        require(
            min(k["whole"], k["edge"], *k["gamma"], *k["ceiling"]) >= 0,
            "nonnegative charges",
        )
        require(
            shape(k["velocity"], n - 2, 23)
            and all(x[-1] == y[0] for x, y in pairwise(k["velocity"])),
            "velocity",
        )
        require(
            shape(k["mean"], n, n)
            and all(
                row == list(col)
                for row, col in zip(
                    k["mean"], zip(*k["mean"], strict=True), strict=True
                )
            ),
            "mean matrix",
        )
        require(shape(k["rows"], n, 2, 1 + q // 2, n), "conditional charges")
        for z in k["triangles"]:
            require(shape(z, 8), "triangle shape")
            i, j, l, a, b, f, g, w = z
            require(
                all(0 <= m < n for m in [i, j, l])
                and a in [0, 1]
                and b in [0, 1]
                and 0 <= f < q
                and 0 <= g < q
                and w > 0,
                ("triangle", h),
            )
    for piece in tree:
        require(shape(piece, 3, n, n), "quadratic controls")
        for A in piece:
            require(
                all(
                    x >= 0 and x == A[j][i]
                    for i, row in enumerate(A)
                    for j, x in enumerate(row)
                ),
                "symmetric nonnegative part",
            )
    bounds = data["bounds"]
    require(len(bounds) == len(tree), "bound count")
    for d, (l, h) in zip(bounds, pairwise(nodes), strict=True):
        require(
            any(d == v and a <= l < h <= b for a, b, v in THRESHOLDS), ("band", l, h, d)
        )
    return [F(x, 10**6) for x in nodes], laws, tree, bounds


def angles(methods):
    import cyclic
    import polygons

    with TemporaryDirectory(
        prefix="werner-polygons-", ignore_cleanup_errors=True
    ) as td:
        for j, source, check in [
            (1, "words", polygons.price),
            (2, "cycles", cyclic.summary),
        ]:
            if j in methods:
                path = Path(td) / source
                run(
                    [
                        os.environ.get("CXX", "c++"),
                        "-std=c++20",
                        "-O3",
                        "-ftrapv",
                        HERE / (source + ".cpp"),
                        "-o",
                        path,
                    ],
                    check=True,
                )
                check(path)


def first(k):
    import geometry
    import moments
    import spectral

    c = geometry.Chart(k["knots"])
    require(geometry.HEIGHT == LEVEL, "hemisphere")
    g, h = moments.gram(k, c)
    w = moments.budget(k, c)
    pay, top, pivots = spectral.test(k, c, g, h, w)
    require(len(pivots) == k["period"] + 24, "primary frequency count")
    return (c.z, k, pay, top), len(pivots)


def second(k):
    import alternate
    import reverse

    c = alternate.Grid(k)
    pay, top, count = reverse.second(k)
    require(count == 2 * k["period"], "secondary frequency count")
    return (c.z, pay, top, k), count


def interval(methods, values):
    nodes, laws, terms, bounds = values
    for j in methods:
        total = 0
        rows = []
        for i, k in enumerate(laws):
            row, c = (first if j == 1 else second)(k)
            total += c
            rows.append(row)
            print(
                "Path",
                j,
                "node",
                nodes[i],
                "checked",
                c,
                "frequency matrices.",
                flush=True,
            )
        for (a, b), (s, t), part, d in zip(
            pairwise(rows), pairwise(nodes), terms, bounds, strict=True
        ):
            for item in (a, b):
                item[1 if j == 1 else 3]["excess"] = max(d, 1) * 10**12

            if j == 1:
                import segments

                require(
                    segments.inspect(part, segments.controls(a, b, s, t)) == 1,
                    "single interval",
                )
            else:
                import reverse

                require(reverse.segment(s, t, a, b, part) == 1, "single segment")
        print(
            "Path",
            j,
            "total",
            total,
            "matrices and",
            len(terms),
            "closed intervals.",
            flush=True,
        )
        if j == 1:
            earlier = rows
        elif 1 in methods:
            for (z, _, p, B), (z1, p1, B1, _) in zip(earlier, rows, strict=True):
                require(z == z1 and p == p1, "coefficient comparison")
                require(
                    all(
                        abs(x - y) < F(1, 10**22)
                        for r, q in zip(B, B1, strict=True)
                        for x, y in zip(r, q, strict=True)
                    ),
                    "zero-mode consistency",
                )


def inputs():
    raw = json.loads((HERE / "laws.json").read_bytes())
    check_integers(raw)
    require(len(raw) == 2, "two ranges")
    low = validate(raw[0], 18000, 100000)
    high = validate(raw[1], 100000, 154500)
    shape0 = json.loads((HERE / "polygons.json").read_bytes())
    check_integers(shape0)
    require(len(shape0["co"]) == 13 and shape0["slope"] == 38392636, "polygon data")
    require(F(691928761, 10**9) < LEVEL < F(691999, 10**6), "hemisphere value")
    for nodes, laws, controls, d in [low, high]:
        print(
            len(laws),
            "nodes,",
            sum(len(k["triangles"]) for k in laws),
            "triangle prices,",
            len(controls),
            "closed intervals.",
            flush=True,
        )
    return low, high


def check(methods):
    low, high = inputs()
    for group in [low, high]:
        interval(methods, group)
    angles(methods)
