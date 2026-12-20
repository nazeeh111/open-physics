"""Certificates for the location of maximizing signs of a degree-eleven kernel."""

import json
import os
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import pairwise
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HASH = {
    "laws.json": "2f8778b489a4cab21a3dc691966cbb7a02865c4d3beafb0efc76f3ef58258913",
    "near.json": "dee41274c40a5cadd6b0da7c5cf7285a5a06acd3e099d7f5a3d8073758beba8f",
    "polygons.json": "0dd1a7e5cdc6881b17d037d6fd55690cb30ae208021325c7fd402f290fb53842",
}
UNIT = 10**18
START = 100000
FINISH = 154500
LEVEL = F(36280087644741, 52428800000000)
PARTS = ("inputs", "polygons", "near", "intervals")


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


def read(name):
    raw = (HERE / name).read_bytes()
    require(sha256(raw).hexdigest() == HASH[name], ("file digest", name))
    x = json.loads(raw)
    check_integers(x)
    return x


def shape(v, *dims):
    if not dims:
        return type(v) is int
    return (
        isinstance(v, list)
        and len(v) == dims[0]
        and all(shape(t, *dims[1:]) for t in v)
    )


def validate(data):
    nodes, laws, tree = (data[k] for k in ("nodes", "certificates", "controls"))
    require(
        nodes[0] == START
        and nodes[-1] == FINISH
        and len(nodes) == len(laws) == 1 + len(tree),
        "endpoints",
    )
    require(all(s < t for s, t in pairwise(nodes)), "increasing nodes")
    require(F(1, 2) - F(FINISH, 10**6) == F(691, 2000), "polygon endpoint")
    n = 11
    for h, k in zip(nodes, laws, strict=True):
        q = k["period"]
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
    return [F(x, 10**6) for x in nodes], laws, tree


def inputs():
    data = read("laws.json")
    near = read("near.json")
    shape0 = read("polygons.json")
    require(len(shape0["co"]) == 13 and shape0["slope"] == 38392636, "polygon data")
    require(
        shape(near["matrices"], 13, 6, 6)
        and [len(v) for v in near["tests"]] == [96, 12],
        "secant data",
    )
    require(F(691928761, 10**9) < LEVEL < F(173, 250), "score comparison")
    values = validate(data)
    print(
        "Digests and shapes checked.",
        len(values[1]),
        "nodes,",
        sum(len(q["triangles"]) for q in values[1]),
        "triangle prices.",
        flush=True,
    )
    return values, near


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


def near(methods, body):
    if 1 in methods:
        import equator

        equator.run(body)
    if 2 in methods:
        import deviation

        deviation.check(body)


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
    nodes, laws, terms = values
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
        for (a, b), (s, t), part in zip(
            pairwise(rows), pairwise(nodes), terms, strict=True
        ):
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


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=PARTS)
    parser.add_argument("--path", choices=["first", "second", "both"], default="both")
    arg = parser.parse_args()
    methods = {"first": [1], "second": [2], "both": [1, 2]}[arg.path]
    values, body = inputs()
    if arg.part in (None, "polygons"):
        angles(methods)
    if arg.part in (None, "near"):
        near(methods, body)
    if arg.part in (None, "intervals"):
        interval(methods, values)
    if arg.part is None and len(methods) == 2:
        print("Both proofs passed for the specified degree-eleven kernel.")
        print("There is no sign norm estimate here for the remaining interval.")
    else:
        print(
            "Selected checks passed. A full replay requires both paths and all parts."
        )


if __name__ == "__main__":
    main()
