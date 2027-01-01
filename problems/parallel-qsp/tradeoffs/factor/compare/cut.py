"""Produce a standard two-group certificate for a central root inventory.

The alternative --incumbent argument accepts a raw polish record, checked
at its own stated precision. If successful the separate lift checker will
recheck every lower and upper bound, independently of this proposal.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path

from crossing import complete, product
from shared import PARAMS, factor, lc, mate, need, orientation, sites


def solve(doc, incumbent=None):
    z, data, pool = sites(doc)
    bits = 32
    if incumbent is not None:
        from polish_check import verify

        bits = incumbent["bits"]
        need(type(bits) is int and 8 <= bits <= 128, "shared bit range")
        verify(data, pool, incumbent, bits, PARAMS)
    need(all(abs(a) <= F(1, 2) for a, _, _ in z), "standard E records require |a| <= 1/2")
    counts = [c for _, _, c in z]
    result = complete(z, sum(counts) // 2)
    if result is None:
        return None
    candidate, cover = result
    minus = lc.values(z, F(-1))
    plus = lc.values(z, F(1))

    def peak(c):
        a, b = product(minus, c), product(plus, c)
        return (["-1" if a >= b else "1", -1, "E"], max(a, b))

    def price(row):
        return peak(row)[1] * peak(mate(z, row))[1]

    if incumbent is not None:
        trial = orientation(z, incumbent["slots"])
        if price(trial) <= price(candidate):
            candidate = trial
    proof = {
        "input": lc.fingerprint(doc),
        "bits": bits,
        "rounds": 0,
        "geometry": {"theta": "1/2", "tests": ["?"] * len(z)},
        "row": list(candidate),
        "peaks": [peak(row)[0] for row in (counts, candidate, mate(z, candidate))],
        "cover": cover,
    }
    lc.verify(doc, proof, exact=True)
    return proof


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--incumbent", type=Path)
    args = ap.parse_args()
    doc = lc.read(args.input)
    saved = lc.read(args.incumbent) if args.incumbent else None
    proof = solve(doc, saved)
    if proof is None:
        raise SystemExit("No single quota improves the universal lower bound.")
    with args.output.open("x", encoding="utf-8") as stream:
        stream.write(factor.encode(proof) + "\n")
    lc.show(lc.verify(doc, lc.read(args.output), exact=True))
