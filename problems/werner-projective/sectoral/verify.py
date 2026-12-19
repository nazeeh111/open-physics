"""Offline proof checks for sectoral projections and the cubic norm on the sphere."""

import sys
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from json import loads
from math import comb
from os import environ
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PINS = {
    "balance100": "932b250ff226a6e453a4aa26940c3abb720ff711657c023904d5b372dc7a96da",
    "balance40": "835fee8ea1a210aba7238fd1e4d605bdeb49ca930ff15e31c8a59631aed72463",
    "degree3": "267c6a246f57b0d12f0f6bcbb3c605bd43ddc99bb7c54821adefce430db38f72",
    "erase100": "88fc4536dd68352f8bf4f2e3480aad8c1a6cbd3c2ab6182d2d16fa6113fcf99f",
    "erase40": "ba3793d6d392e8ef87c77de0f4951a254ef4de3789497023b622dc73fbfa04a2",
    "octet": "98557cd58b9245dace0d8a551e4cf9bd735a351b165ec6ae90a8698bdfd611d5",
    "polygons": "0dd1a7e5cdc6881b17d037d6fd55690cb30ae208021325c7fd402f290fb53842",
    "strips": "23bdf11514adc0c2cf0d494e41358f4b5abf8067835efb7509fe6c939dbc5025",
}
FILES = {
    "README.md",
    "verify.py",
    "backward.py",
    "curve.py",
    "mixture.py",
    "three.py",
    "forward.py",
    "geometry.py",
    "roots.py",
    "small.py",
    "spectral.py",
    "cycles.cpp",
    "words.cpp",
    "waves.cpp",
    "redistribute.cpp",
} | {k + ".json" for k in PINS}


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def manifest():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split()
        check(name in FILES and name not in seen, "invalid manifest")
        path = ROOT / name
        check(
            not path.is_symlink() and sha256(path.read_bytes()).hexdigest() == digest,
            name,
        )
        if path.suffix == ".json":
            check(digest == PINS[path.stem], "input digest")
        seen.add(name)
    check(seen == FILES, "incomplete manifest")


def basis(j):
    return Q((2 * j + 1) * comb(2 * j, j), 4**j)


def pin_parameters():
    from geometry import B0, LAMBDA

    check(B0 == Q(36280087644741, 52428800000000), "hemisphere score")
    a, b = Q("1.487216128125"), Q("1.327860331875")
    check(a == -LAMBDA[1] * basis(3) and b == LAMBDA[2] * basis(5), "sectoral erasure")
    check(Q(13, 20) < min(a, b) and Q(9, 8) < Q(7, 10) * basis(3), "sectoral range")
    check(basis(1) == Q(3, 2), "linear coefficient")
    specs = {
        "degree3": (".5", "1.125", "0", ".985"),
        "balance40": (".4", ".65", ".65", ".988"),
        "balance100": ("1", ".65", ".65", ".988"),
        "erase40": (".4", a, b, ".987"),
        "erase100": ("1", a, b, ".987"),
    }
    for name, v in specs.items():
        d = loads((ROOT / (name + ".json")).read_bytes())
        check(
            tuple(Q(d[k]) for k in ("tilt", "h3", "h5", "rho")) == tuple(map(Q, v)),
            name,
        )
        order = 3 if name == "degree3" else 11
        params = (
            (6, 84, Q(".49"), [0, Q(".32"), Q(".65"), 1])
            if order == 3
            else (22, 112, Q(".87"), [0, Q(".38"), 1])
        )
        check(
            (d["degree"], d["period"], Q(d["core"]), list(map(Q, d["split"])))
            == params,
            name,
        )
        check(
            d["scale"] == 10**10
            and d["taper"] == 1
            and len(d["affine"]) == (order + 1) // 2,
            name,
        )
    return specs


def scalar():
    # The three real two-by-two differences for the even and odd radial forms.
    def psd(p, q, r):
        check(min(p, r) >= 0 and p * r >= q * q, "radial form")

    t = Q(7, 10)
    x, y, z = Q("9.1875"), Q("8.16"), Q("1.63")
    psd(y - 7 * t + 3, -y * z + Q(35, 2) * t, x + y * z * z - Q(175, 4) * t)
    psd(y, -y * z, x + y * z * z - Q(105, 8) * t)
    u, v = Q(".962"), Q(".735")
    w = 21 * t / 16
    psd(u * v * v - w + Q(3, 2), -5 * u * v + 5 * w, 25 * (u - w))

    h = Q(3, 5)
    check(
        Q(".8") * h + Q(".57") * h**3 > 35 * t / 8 * Q(3, 8) * Q(4, 5) ** 3,
        "height limit",
    )
    check(
        Q(".7241") - Q(".5656") == Q(".1585") < Q(".58") * (1 - Q(".6438")),
        "dipole bound",
    )
    check((Q(1, 2) - Q(".1545")) == Q(691, 2000), "first cap")
    H = Q(3, 4) - 7 * t / 64
    check(
        Q(".5656") + Q(".3562") * 3 * (Q(1, 2) - Q(".219")) ** 2 < H == Q(431, 640),
        "cubic cap",
    )

    # Complex strip and integrated curvature bounds.
    r = Q(".12")
    y = Q(".55")
    check(
        Q(".61") * y + Q("1.26") * y**3 > Q(".522") and y * y / (1 + y * y) < Q(1, 4),
        "real roots",
    )
    check(
        r * (Q(".61") - Q("1.75") * Q("1.26") * r * r) > Q(".522") / 9,
        "complex boundary",
    )
    check((y + r) ** 2 < Q(".46") * (1 - r * r), "complex height")
    check((2 * Q(".25") + h * h) / 3 < Q(".3"), "curvature range")
    gain = (Q("1.5") * Q(".7") + Q(".5") * Q(".7") ** 2) / 2
    check(
        gain == Q(".6475") and Q(".57") / 2 + Q(".9") * gain > Q(".86"),
        "curvature gain",
    )

    vis = Q(173, 250)
    U = Q(".72411632061845")
    check(
        (vis - H) / (U - H) > Q(".36627") and (vis - H) * 4 / 9 == Q(33, 4000),
        "sphere event",
    )
    pi = Q(22, 7)
    eps = (pi / 32) ** 2 / 12 * (1 + Q(2, 3) + pi**2 / 256)
    score = vis * (1 - (1 + t) * eps)
    check(
        score > Q(".69038")
        and (score - H) / (U - H) > Q(1, 3)
        and (score - H) * 4 / 9 > Q(3, 400),
        "grid event",
    )
    leading = Q(2 * 11, 20160) * Q(105, 2) ** 2
    charge = leading * Q(4, 27) ** 2
    check(
        (1 - Q(".368")) * Q(11, 256) - Q(".368") * charge > Q(".0028"), "fifth moment"
    )
    print("Scalar, hemisphere and event comparisons passed.", flush=True)


def build(name, out):
    exe = Path(out) / name
    run(
        [
            environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-ftrapv",
            str(ROOT / (name + ".cpp")),
            "-o",
            str(exe),
        ],
        check=True,
    )
    return exe


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument(
        "--only",
        choices=(
            "first",
            "second",
            "constants",
            "branch",
            "polygons",
            "matrices",
            "meridians",
        ),
    )
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()
    if sys.flags.optimize:
        raise RuntimeError("Leave assertions enabled.")
    manifest()
    sys.path.insert(0, str(ROOT))
    matrices = pin_parameters()
    scalar()
    part = args.only
    measures = []
    four = []
    for first in [True, False]:
        if part == ("second" if first else "first"):
            continue

        def selected(name):
            return part in (None, "first", "second", name)

        if selected("branch"):
            import three
            from curve import compare
            from mixture import alternative, primary
            from roots import audit

            four.append((three.first if first else three.second)())
            measures.append((primary if first else alternative)())

            (compare if first else audit)(loads((ROOT / "strips.json").read_bytes()))
        if selected("polygons") or selected("meridians"):
            with TemporaryDirectory(
                prefix="sectoral-", ignore_cleanup_errors=True
            ) as out:
                if selected("polygons"):
                    if first:
                        from small import price as price_rows
                    else:
                        from spectral import summary as price_rows
                    exe = build("words" if first else "cycles", out)
                    for cubic in (True, False):
                        price_rows(exe, cubic)
                if selected("meridians"):
                    run([build("waves" if first else "redistribute", out)], check=True)
        if selected("matrices"):
            for name in matrices:
                path = ROOT / (name + ".json")
                print("Checking", name, flush=True)
                if first:
                    import forward

                    forward.helm(*forward.load(path), verbose=args.verbose)
                else:
                    import backward

                    backward.check_data(path, verbose=args.verbose)
    if len(measures) == 2:
        check(max(a for a, b in four) <= min(b for a, b in four), "four-pair enclosure")
        check(
            max(a for a, b in measures) <= min(b for a, b in measures),
            "mixture mismatch",
        )
    if part is None:
        print("Both replays passed. The locality test at 173/250 remains open.")
    else:
        print("Passed selected checks only.", part)


if __name__ == "__main__":
    main()
