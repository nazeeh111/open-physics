"""Verify the restriction on rotations of the first six odd components.

No optimizers, external data or network are needed. Requires Python 3.10+
and a C++20 compiler with signed 128-bit integers.
"""

import json
import os
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "rotor.json": "0d5368fb83646c7813f17076ba2f50fd0b518c2ab740aa88e0398181668737bb",
    "polygons.json": "0dd1a7e5cdc6881b17d037d6fd55690cb30ae208021325c7fd402f290fb53842",
    "rotations.json": "e59ac0d8fc0115769669b077f9116b31dd402064728a36b3240df2a86c47ff2b",
}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def inputs():
    for key, h in PINS.items():
        require(sha256((HERE / key).read_bytes()).hexdigest() == h, key)
    data = json.loads((HERE / "rotor.json").read_bytes())
    ms = data["matrices"]
    rows = data["records"]
    require(len(ms) == 13 and len(rows) == 87, "data size")
    require({r["matrix"] for r in rows} == set(range(len(ms))), "matrix index")
    for t in rows:
        require(
            all(
                type(t[k]) is int
                for k in ("s", "x", "w", "pay", "g0", "beta", "g", "gamma", "matrix")
            ),
            "record",
        )
        require(
            0 < t["pay"] < 10**8 and 1 <= t["x"] <= 20 and 1 <= t["w"] <= 20, "scales"
        )
        require(t["s"] in (3, 5), "order")
        t["E"] = ms[t["matrix"]]
    require(sum(t["s"] == 3 for t in rows) == 56, "order three count")
    return rows


def build(name, folder):
    exe = folder / name
    run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-ftrapv",
            "-O3",
            HERE / (name + ".cpp"),
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


def compare(exe, path, charges):
    with path.open("r") as f, Popen([exe], stdin=f, stdout=PIPE, text=True) as child:
        rows = 0
        worst = F(0)
        for line in child.stdout:
            j, num, peak, *_ = map(int, line.split())
            require(rows == j and 0 <= num and 0 <= peak <= num, ("output", line))
            denom, price = charges[j]
            v = F(num, denom)
            print(
                exe.name,
                "row",
                j,
                "mean rounded up times 10^12",
                -(-v * 10**12 // 1),
                "allowance times 10^12",
                int(price * 10**12),
                flush=True,
            )
            require(v <= price, ("loss budget", j, v, price))
            worst = max(worst, v / price)
            rows += 1
        require(child.wait() == 0 and rows == len(charges), "incomplete certificate")
        print(
            "Largest used fraction of an allowance, rounded up times 10000",
            -(-worst * 10**4 // 1),
            flush=True,
        )


def main_case(rows, folder):
    import domain
    import tables

    target = folder / "controls"
    charges = []
    groups = {3: [], 5: []}
    with target.open("w") as f:
        tables.header(f)
        for i, t in enumerate(rows):
            r, y, v, *_ = tables.chunk(f, i, t)
            price = F(t["pay"], 10**10)
            charges.append((tables.GG * 9 * t["x"], price))
            groups[t["s"]].append(domain.ellipse(t, r, y, v, price))
        print(-1, file=f)
    for s in groups:
        filled = domain.cover(s, groups[s])
        print(
            "Order", s, "vertical strips with overlapping ellipses", filled, flush=True
        )
    compare(build("meridian", folder), target, charges)


def repeat(rows, folder):
    import recalc
    import sections

    charges = []
    groups = {3: [], 5: []}
    target = folder / "secondary"
    with target.open("w") as f:
        recalc.start(f)
        for i, t in enumerate(rows):
            r, y, v, nu, *_ = recalc.emit(i, t, f)
            price = F(t["pay"], 10**10)
            charges.append((recalc.N * 9 * nu, price))
            groups[t["s"]].append(sections.item(t, r, y, v, price))
        print(-1, file=f)
    for s in groups:
        count, fail = sections.sweep(s, groups[s])
        require(not fail, ("uncovered rectangles", fail))
        print("Order", s, "strips covered by rectangles", count, flush=True)
    compare(build("scales", folder), target, charges)


def check():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--only", choices=["other", "small", "primary", "secondary"])
    opt = ap.parse_args()
    rows = inputs()
    with TemporaryDirectory(ignore_cleanup_errors=True, prefix="rotations-") as z:
        tmp = Path(z)
        if opt.only in (None, "other"):
            import orthogonal
            import rotations

            import finite

            finite.main()
            rotations.main()
            orthogonal.main()
        if opt.only in (None, "small"):
            import small
            import spectral

            small.price(build("words", tmp))
            spectral.summary(build("cycles", tmp))
        if opt.only in (None, "primary"):
            main_case(rows, tmp)
        if opt.only in (None, "secondary"):
            repeat(rows, tmp)
    if opt.only is not None:
        print("Passed component", opt.only)
    else:
        print(
            "Both calculations passed. With the stated rotational restriction the score is below 0.691999."
        )
        print("No unrestricted sign bound is asserted.")


if __name__ == "__main__":
    check()
