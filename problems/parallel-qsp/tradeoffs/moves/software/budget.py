"""Move schedule for the two-row example in Sections 6 to 8.

The output concerns the constructed family only. It uses the inequalities
in the manuscript and does not expand the large common polynomial.
"""

from argparse import ArgumentParser
from fractions import Fraction
import json


def inputs(pairs, moves, eta):
    if type(pairs) is not int or pairs < 1:
        raise ValueError("pairs must be a positive integer")
    if type(moves) is not int or moves < 0:
        raise ValueError("moves must be a nonnegative integer")
    if type(eta) is not Fraction or not 0 < eta <= Fraction(1, 10**6):
        raise ValueError("eta must be a rational number in (0, 1/1000000]")


def prefix(levels, depth):
    """Number of switched labels after correcting this many levels."""
    if type(levels) is not int or type(depth) is not int or not 0 <= depth <= levels:
        raise ValueError("invalid level range")
    if levels < 1:
        raise ValueError("at least one level is required")
    total = 4 * ((levels - depth + 3) * (1 << depth) - levels - 3)
    return total + 4 * (depth == levels)


def plan(pairs, moves, eta=Fraction(1, 10**6)):
    """Return exact integer counts and rational bounds for log K_E."""
    inputs(pairs, moves, eta)
    levels = (pairs + 1).bit_length() - 1
    leaves = 1 << levels
    # Delta = 2^(-16 L - 2) and ell = 11/(2 Delta) is integral.
    ell = 11 << (16 * levels + 1)
    degree_r = 6 * leaves - 2 * levels - 4
    tests = 3 * leaves - 4
    m = pairs + 2 * degree_r
    degree_a = 2 * m + 2 * (tests - 1) + 64 * m * ell

    # E_0 is feasible. The extra upper sentinel is never evaluated.
    lo, hi = 0, levels + 1
    while lo + 1 < hi:
        j = (lo + hi) // 2
        if prefix(levels, j) <= moves:
            lo = j
        else:
            hi = j
    remaining = levels - lo
    # ceil(log2(moves + 1)) equals moves.bit_length(), including zero.
    height = max(0, (levels - 21 - moves.bit_length()) // 3)
    lower = Fraction(0)
    if height:
        lower = eta * (Fraction(3 * height, 20) - Fraction(1, 49))
    if moves == 0:
        lower = max(lower, Fraction(3 * levels, 10) * eta)
    upper = Fraction(51 * remaining, 100) * eta + 220 * eta**3 if remaining else Fraction(0)
    return {
        "pairs": pairs,
        "move_budget": moves,
        "eta": str(eta),
        "levels": levels,
        "tests": tests,
        "row_degree": m + degree_a,
        "levels_corrected": lo,
        "moves_used": prefix(levels, lo),
        "moves_sufficient_for_cost_one": 2 * degree_r,
        "stationary_height": height,
        "log_cost_lower": str(lower),
        "log_cost_upper": str(upper),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=int)
    parser.add_argument("moves", type=int)
    parser.add_argument("--eta", type=Fraction, default=Fraction(1, 10**6))
    parser.add_argument("--table", action="store_true", help="also print all prefix counts")
    try:
        args = parser.parse_args()
        rec = plan(args.pairs, args.moves, args.eta)
        if args.table:
            rec["prefix_costs"] = [
                prefix(rec["levels"], j) for j in range(rec["levels"] + 1)
            ]
        print(json.dumps(rec, indent=2, sort_keys=True))
    except (ValueError, ZeroDivisionError, OverflowError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
