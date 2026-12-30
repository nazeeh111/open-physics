"""Repeat the finite study. Reuse completed certificates without re-solving."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import json

from math import comb
from solve import solve
from threshold import level
from verify import coefficients, need, read, verify, display

BITS = 30
CASES = Path(__file__).resolve().parent.parent / "cases"


def requests():
    for d in ("0", "1/20", "1/12", "1/10", "4/27", "1/4", "49/100", "1/2"):
        yield 2, 1, Q(d)
    for k in (4, 8, 12):
        for s in range(4):
            yield k, s, Q(1, 5)
    for d in ("1/100", "1/20", "1/12", "9/100", "1/4", "2/5", "49/100"):
        for s in (1, 2):
            yield 6, s, Q(d)


def stem(k, s, d):
    return f"k{k}-s{s}-{d.numerator}-{d.denominator}"


def sources():
    # For each even profile the entries are coefficients of powers of y=x^2.
    for k, s, d in requests():
        yield stem(k, s, d), k, s, d, None, "Chebyshev"
    examples = {
        "window": [Q(n) for n in (0, 0, 16, -32, 16)],
        "filter": [Q(comb(8, j), (-8)**j) for j in range(9)],
    }
    for name, c in examples.items():
        for s in range(4):
            yield f"{name}-s{s}", len(c)-1, s, Q(1, 100), c, name


def ensure(path, data, make):
    if make and not path.exists():
        with path.open("x", encoding="ascii") as stream:
            stream.write(data)
    need(path.read_text(encoding="ascii") == data, "reference mismatch")


def entire(folder, make=False):
    if make:
        folder.mkdir(exist_ok=True)
    table = ["case,k,spares,error,level,lower,upper,words,dual_atoms,leaves"]
    for label, k, s, d, profile, name in sources():
        path = folder / (label + ".json")
        if profile:
            inp = folder / (name + ".json")
            ensure(inp, json.dumps(list(map(str, profile))) + "\n", make)
            need(coefficients(inp, k) == profile, "input")
        if make and not path.exists():
            doc, _, steps = solve(k, s, d, BITS, other=profile)
            data = json.dumps(doc, indent=2) + "\n"
            need(len(data) <= 1000000, "record size")
            ensure(path, data, True)
            print(path.name, "pivots", steps, flush=True)
        doc = read(path)
        lo, hi, leaves = verify(doc, k, s, d, Q(1, 1 << BITS), profile)
        support = sum(c != "0" for c in doc["coefficients"])
        row = [name, k, s, str(d), level(s, d) if profile is None else "",
               display(lo), display(hi, up=True), support, len(doc["dual"]), leaves]
        table.append(",".join(map(str, row)))
        print(table[-1], flush=True)
    ensure(folder / "results.csv", "\n".join(table) + "\n", make)
    print("Verified", len(table) - 1, "continuous upper and exact rational lower bounds")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--make", type=Path)
    args = p.parse_args()
    entire(args.make or CASES, args.make is not None)


if __name__ == "__main__":
    main()
