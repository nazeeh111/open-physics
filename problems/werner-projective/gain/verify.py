"""Proof replay for conditional absolute values in the Werner sign bound."""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

from estimates import UP, check
from legendre import need

HERE = Path(__file__).resolve().parent
PIN = "03e35af5a8c2612e9d7e57d9595f127457da97624e1d4661ffc8182ed12f332f"


def load():
    buf = (HERE / "test.json").read_bytes()
    need(sha256(buf).hexdigest() == PIN, "changed certificate data")
    data = json.loads(buf)
    need(set(data) == {"axes", "roots", "choices"})
    need(
        len(data["axes"]) == 257
        and len(data["roots"]) == 35
        and len(data["choices"]) == 2329
    )
    return data


def check_outputs(result, mu, exact):
    z, o, l, m, s, t = result
    need(z == mu if exact else 0 <= mu - z < F(2, 10**26))
    for x, y in zip((1 - z, o, l, m, s, t), UP, strict=True):
        need(0 < x < y, ("invalid enclosure", x, y))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument(
        "--part", choices=("all", "legendre", "cosine", "final"), default="all"
    )
    part = ap.parse_args().part
    data = load()
    print("Data SHA256", PIN, flush=True)
    from geometry import axis_moment

    mu = axis_moment(data["axes"])
    check()
    if part in ("all", "legendre"):
        import legendre

        check_outputs(legendre.test(data), mu, True)
    if part in ("all", "cosine"):
        import cosine

        check_outputs(cosine.test(data), mu, False)
    if part in ("all", "final"):
        import cells

        cells.verify()
    if part == "all":
        print("Both angular proofs and finite comparisons passed.")
        print(
            "Using the cited cap and small-moment bounds: vc < 0.6923157, KG(3) > 1.44442773."
        )
        print("This leaves 173/250 undecided.")
    else:
        print("Selected part passed:", part)


if __name__ == "__main__":
    main()
