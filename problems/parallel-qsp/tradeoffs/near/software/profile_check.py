"""Generate and check the three equal peaks used for illustration.

The integer proof of the three equal heights precedes all plotting.
Angle conversion and sample coordinates are only for display.
"""

from argparse import ArgumentParser
from json import dumps, loads
from math import acos, cos, pi
from pathlib import Path

import near_cert as cert

N, M = 40, 6
BASE = Path(__file__).resolve().parent.parent


def data(stored=None):
    cert.BITS = 260
    cert.S = 1 << cert.BITS
    cert.L = cert.I(*cert.series(1, 3))
    b, z, h, u, *_ = cert.tied(N, M, stored)
    e, i = cert.stationary(N, M, u, cert.box(M) / N)
    xE, xI = 1 - h * e, 1 - h * i
    cert.check(-1 < b < xI < z < xE < 1, "root and peak order")
    return {
        "N": N,
        "m": M,
        "scale_bits": cert.BITS,
        "b": cert.endpoints_record(b),
        "z": cert.endpoints_record(z),
        "xi": cert.endpoints_record(u),
        "inner": cert.endpoints_record(xI),
        "outer": cert.endpoints_record(xE),
    }


def picture(d):
    def mid(key):
        return sum(d[key]) / (2 << d["scale_bits"])

    def theta(key):
        return acos(-mid(key)) / pi

    b, z = mid("b"), mid("z")
    peaks = [0, theta("inner"), theta("outer")]
    roots = [theta("b"), theta("z"), 1]
    xs = sorted(set([j / 160 for j in range(161)] + peaks + roots))
    out = [r"\draw[pCurve] plot coordinates {"]
    for v in xs:
        x = -cos(pi * v)
        y = abs((x - b) / (1 + b)) ** N * abs((x - z) / (1 + z)) ** M * (1 - x) / 2
        cert.check(0 <= y < 1 + 1.0e-12, "sample above maximum")
        if v in peaks:
            cert.check(abs(y - 1) < 1.0e-12, "height consistency")
        out.append(f" ({v:.5f},{y:.5f})")
    out.append("};")
    for v in peaks:
        out.append(rf"\fill[pTeal] ({v:.5f},1) circle[radius=2.4pt];")
    for v in roots:
        out.append(
            rf"\draw[pRust,fill=white,line width=.9pt] ({v:.5f},0) circle[radius=2.2pt];"
        )
    return "\n".join(out) + "\n"


def main():
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="print the exact parameter brackets")
    mode.add_argument("--tex", action="store_true", help="print the plotting coordinates")
    opt = cli.parse_args()
    if opt.json:
        print(dumps(data(), indent=2, sort_keys=True))
        return
    source = (BASE / "cases" / "profile.json").read_text(encoding="utf8")
    d = data(loads(source))
    cert.check(dumps(d, indent=2, sort_keys=True) + "\n" == source, "profile certificate")
    tex = picture(d)
    if opt.tex:
        print(tex, end="")
    else:
        path = BASE / "profile.tex"
        if not path.exists() and BASE.name == "anc":
            path = BASE.parent / path.name
        cert.check(path.read_text(encoding="utf8") == tex, "profile drawing")
        print("Degree-47 equal heights and plotted coordinates verified.")


if __name__ == "__main__":
    main()
