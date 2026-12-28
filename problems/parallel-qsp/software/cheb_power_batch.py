"""Recompute the compressed Chebyshev-power study and compare every row."""

from argparse import ArgumentParser
from csv import DictWriter
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction
from io import StringIO
from pathlib import Path

from cheb_power_check import check, parameters, trials
from power_words import capped_runs
from verify import read, require

ORDERS = {
    2: (1, 3, 17, 23),
    4: (
        1,
        2,
        3,
        5,
        7,
        9,
        11,
        13,
        15,
        17,
        19,
        21,
        23,
        25,
        27,
        29,
        31,
        63,
        127,
        1001,
        4097,
        9215,
        9217,
    ),
    6: (3, 5, 11, 63, 127, 1001, 46657),
    8: (3, 7, 31, 127, 1023, 36 * 8**4 - 1, 36 * 8**4 + 1, 262145),
    10: (9, 10**6 + 1),
    12: (11, 1001, 36 * 12**4 - 1, 36 * 12**4 + 1, 12**6 + 1),
    14: (10**8 + 1,),
    16: (16**6 + 1,),
    18: (10**30 + 1,),
    32: (10**60 + 1,),
}


def decimal(q, upper):
    ctx = Context(prec=13, rounding=ROUND_CEILING if upper else ROUND_FLOOR)
    return str(ctx.divide(Decimal(q.numerator), Decimal(q.denominator)))


def tag(m, p):
    return f"t{m}-{p}" if p < 10**12 else f"t{m}-large"


def row(folder, m, p, build):
    case = tag(m, p)
    inp = folder / f"{case}.json"
    dst = folder / f"{case}.proof.json"
    if build:
        from cheb_power import run
        from solve import save

        if not inp.exists():
            save([m, p], inp)
    pair = read(inp)
    require(parameters(pair) == (m, p), "wrong benchmark input")
    if build and (not dst.exists() or read(dst)["stage"] == "seed"):
        run(pair, dst, resume=dst.exists())
    doc = read(dst)
    report = check(doc, pair)
    lo, hi = report["bounds"]
    n = trials(lo)
    require(n == trials(hi), "unresolved trial count")
    s = doc["best"]
    paired = s == s[::-1]
    cap = m * p // 2
    depth = cap if paired else 2 * cap
    # Verify the equal-removal price K0 = 3+2 sqrt(2) by squaring.
    l = Fraction(14142135623730950, 10**16)
    u = l + Fraction(1, 10**16)
    require(
        l * l < 2 < u * u and trials(3 + 2 * l) == trials(3 + 2 * u), "radical price"
    )
    # When p is even, two identical polynomials have cost one.
    baseline = trials(3 + 2 * u) if p % 2 else trials(1)
    same_lo, same_hi = capped_runs(p, m)
    delta = Fraction(1, p) if p % 2 else Fraction(0)
    return {
        "id": case,
        "order": m,
        "power": p,
        "degree": 2 * m * p,
        "cap": cap,
        "mode": report["stage"],
        "tested": report["legal"],
        "extra": report["cuts"],
        "largest_difference": max(map(abs, s)),
        "proof_bytes": dst.stat().st_size,
        "K_lo": decimal(lo, False),
        "K_hi": decimal(hi, True),
        "direct_runs": n,
        "direct_depth": depth,
        "direct_queries": 2 * n * depth,
        "direct_copies": 2 * n,
        "balanced_copies_runs": baseline,
        "word_same_cap_runs_lo": same_lo,
        "word_same_cap_runs_hi": same_hi,
        "word_same_cap_query_bound": same_hi * m * p,
        "word_relaxed_runs": 73780,
        "word_relaxed_depth": m * ((p + 1) // 2),
        "word_relaxed_queries": 73780 * m * p,
        "approx_runs": 73780,
        "approx_bias_hi": decimal(delta, True),
    }


def replay(folder, build=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    out = StringIO()
    writer = None
    for m, exponents in ORDERS.items():
        for p in exponents:
            line = row(folder, m, p, build)
            if writer is None:
                writer = DictWriter(out, list(line), lineterminator="\n")
                writer.writeheader()
            writer.writerow(line)
            print(
                line["id"],
                line["K_lo"],
                line["K_hi"],
                line["direct_runs"],
                line["tested"],
                line["extra"],
                flush=True,
            )
    data = out.getvalue().encode()
    target = folder / "certified.csv"
    if build and not target.exists():
        target.write_bytes(data)
    require(target.read_bytes() == data, "published table differs")


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder", type=Path)
    a.add_argument("--build", action="store_true")
    args = a.parse_args()
    replay(args.folder, args.build)
