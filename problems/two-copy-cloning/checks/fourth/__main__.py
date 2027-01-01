"""Bound the leading loss for five rational Hermitian angles.

Both outputs optimize the input state and all Alice channels. 'Free' also
minimizes the coefficient over Bob's two second-order skew corrections.
"""
import argparse
from functools import lru_cache
from fractions import Fraction as Q
import json
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent
price = run_path(str(HERE / "price.py"))
lin = price["lin"]
base = lin["base"]
red = base["red"]
require = lin["require"]
EXAMPLES = {"same": ["X", "Y", None, None, None],
            "cross": ["X", None, None, "Y", None],
            "unused": ["X", None, None, "Y", "Z"],
            "three": [[[1, 0, 0], [0, -1, 0], [0, 0, 0]],
                      None, None, [[0, 1, 0], [1, 0, 1], [0, 1, 0]],
                      [[0, [0, -1], 0], [[0, 1], 0, 0], [0, 0, 0]]]}


def outward(span, places=16):
    lo, hi = span
    require(0 <= lo <= hi, "ordered nonnegative interval")
    d = 10**places
    def decimal(n):
        return f"{n//d}.{n%d:0{places}d}"
    return [decimal((lo*d)//1), decimal(-((-hi*d)//1))]


@lru_cache(None)
def comparison(free):
    return red["reduce"](free), red["constants"](free)


@lru_cache(None)
def price_interval():
    return base["bracket"](base["pencil"]())


def result(data, steps=220):
    angles = lin["read_angles"](data)
    m = len(angles[0])//2
    fixed, n = lin["parts"](angles)
    ans = {"dimension": m, "quantity": "coefficient of epsilon^4 in the optimized score loss"}
    if not any(x for mat in fixed for row in mat for x in row):
        ans.update(status="commuting", fixed={"coefficient": ["0", "0"]},
                   free={"coefficient": ["0", "0"]})
        return ans

    space, cols = lin["variables"](angles, fixed)
    gram = lin["pairing"](space)
    radius = price_interval()
    factor = 16*base["DSTAR"]
    r = len(space)
    ans.update(status="irreducible" if r == 1 else "reducible",
               commutant_dimension=r, price_interval=outward(radius))
    for free in (False, True):
        weights, (alpha, lam) = comparison(free)
        mat = lin["relaxed"](cols, r, weights)
        bare_mat = lin["scale"](mat, factor.inverse())
        bare = lin["least_cost"](bare_mat, gram)
        method, lower, gap = price["price"](n, lin["enclose"](lam), radius, steps)
        multiplier = (2*alpha*alpha)/factor
        cost = lin["plus"](bare_mat, lin["pairing"](space, lower), multiplier)
        err = lin["enclose"](multiplier)[1]*gap/(m if r == 1 else 1)
        ans_loss = lin["least_cost"](cost, gram, err)
        ans_loss = max(ans_loss[0], bare[0]), ans_loss[1]
        # Vanishing of the uncorrected form forces a commuting summand.
        if method == "normal" or not lin["positive"](mat):
            ans_loss, extra, exact = bare, (Q(0), Q(0)), True
        else:
            extra = max(Q(0), ans_loss[0]-bare[1]), ans_loss[1]-bare[0]
            exact = False if r == 1 or extra[0] > 0 else None
        out = {"coefficient": outward(ans_loss), "omitting_unused_constraint": outward(bare),
               "unused_cost": outward(extra), "calculation": method,
               "omission_is_exact": exact}
        if r == 1:
            out["relaxed_in_cubic_field"] = red["encode"](bare_mat[0][0]/gram[0][0])
        ans["free" if free else "fixed"] = out
    return ans


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    select = arg.add_mutually_exclusive_group(required=True)
    select.add_argument("--example", choices=list(EXAMPLES))
    select.add_argument("--angles", help="five exact Hermitian matrices in one JSON file, or - for stdin")
    arg.add_argument("--json", action="store_true")
    arg.add_argument("--steps", type=int, default=220,
                     help="iterations for the optional multiplier search (default 220)")
    args = arg.parse_args()
    try:
        if args.steps < 0:
            raise ValueError("steps must be nonnegative")
        if args.example:
            data = EXAMPLES[args.example]
        else:
            raw = sys.stdin.read() if args.angles == "-" else Path(args.angles).read_text("utf8")
            data = json.loads(raw)
        out = result(data, args.steps)
    except (ValueError, TypeError, KeyError, ArithmeticError, OSError, IndexError) as exc:
        arg.error(str(exc))
    if args.json:
        print(json.dumps(out, indent=2))
        return
    print("Leading score loss, divided by epsilon^4 in the limit.")
    for k, title in [("fixed", "Bob uses just the rotations"),
                     ("free", "Bob also optimizes the quadratic corrections")]:
        print(title, "["+", ".join(out[k]["coefficient"])+"]")
    if out["status"] == "reducible":
        print("Bounds include all invariant summands and allow coupling between them.")
    if out["status"] == "irreducible":
        print("Omitting the unused label is",
              "exact." if out["fixed"]["omission_is_exact"] else "strictly too optimistic.")


if __name__ == "__main__":
    main()
