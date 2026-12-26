"""Use both signs of the trial equation after the shifted-square comparison.

Uses the printed tables. Pass --logs PRIMARY FINITE to match both tables
to the full computations. See certificate/expanded/README.md for the replays.
The transcript match alone cannot establish that the replays were run.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import json
import sys

HERE = Path(__file__).resolve().parent
EXPANDED = HERE.parent / "certificate" / "expanded"
T = run_path(str(EXPANDED / "tables.py"))
P = run_path(str(EXPANDED / "projection.py"))
INTERVAL = run_path(str(HERE / "interval.py"))
REQUIRE = T["require"]
CORNERS = (F(7, 32), F(1, 4))
RATE = F(44, 1000)


def rates(doc):
    REQUIRE(doc["masses"] == [0, 0], "mass multipliers")
    REQUIRE(doc["units"] == T["K"] and F(doc["at"], 10**12) == T["Q"], "trial units")
    costs = Counter()
    for row, rev, w in doc["eigen"]:
        x, y, _, _ = P["V"]["checked_key"](row)
        REQUIRE(type(rev) is int and rev in (0, 1) and type(w) is int, "one-sided term")
        costs[x, y] += 16 * abs(w)
    REQUIRE(set(costs) == set(T["LABELS"]) and sum(costs.values()) == T["N"], "labels or total")
    return [costs[key] for key in T["LABELS"]]


def charge(values, a, *, tangent):
    b = F(1, 2) - a
    # The elementary bound 2 sqrt(a b) <= u a + b/u uses u=17/15 or 1.
    u = F(17, 15) if tangent else F(1)
    coeffs = (a, (u*a+b/u)/4, a/4, b, b/2)
    return sum(x*y for x, y in zip(values, coeffs, strict=True))


def compare(values):
    q = T["Q"]
    d0, d1 = T["DIAGONAL"]
    scale = (T["D"] * T["L"])**2
    # The original unsigned test first puts Lambda below q.
    REQUIRE(T["evaluate"](values) < q and T["slope"]() < 1, "initial comparison")
    REQUIRE(4*(q-1) >= F(5197, 1000) and q < F(23013, 10000), "trial range")
    bounds = [(d0*a + d1*(F(1, 2)-a) + charge(values, a, tangent=True))/scale
              for a in CORNERS]
    price = max(bounds)
    REQUIRE(price < q, "return price")
    cap = (price + RATE*q)/(4*(1+RATE))
    REQUIRE(4*cap - RATE*(q-4*cap) == price, "sign of the slope")
    return cap, bounds


def result(targets, logs=None):
    if not __debug__:
        raise ValueError("run without -O for the strategy checks")
    if logs:
        for path, is_finite in zip(logs, (False, True), strict=True):
            T["transcript"](path, is_finite)
    costs = rates(P["read"]())
    rate = [charge(costs, a, tangent=False)/T["K"] for a in CORNERS]
    REQUIRE(max(rate) < RATE, "slope in the five classes")
    primary, left = compare(T["PRIMARY"])
    finite, right = compare(T["FINITE"])
    REQUIRE(primary < F(574889738306, 10**12), "differentiated rotations")
    REQUIRE(primary < finite < F(57488973831, 10**11), "finite rotations")
    strategy = run_path(str(HERE / "strategies.py"))
    with redirect_stdout(sys.stderr):
        run_path(str(HERE / "score.py"))["main"]()
        strategy["original_bounds"]()
        strategy["permutation_checks"]()
        lo, hi = strategy["bracket"]()
    REQUIRE(4*(4*lo-1) >= F(5197, 1000), "mass lemma applies at the strategy")
    data = INTERVAL["receipt"](lo, hi, primary, strategy["cubic"], targets)
    data.update(status="signed trial comparison from projected tables",
                projection_sha256=P["SOURCE"], trial_score=str(T["Q"]/4),
                eigen_cost_by_class=costs, slope_at_corners=list(map(str, rate)),
                slope_bound=str(RATE), primary_prices=list(map(str, left)),
                finite_prices=list(map(str, right)), finite_upper=str(finite))
    return data


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--logs", type=Path, nargs=2, metavar=("PRIMARY", "FINITE"))
    p.add_argument("--threshold", type=INTERVAL["threshold"], action="append", default=[])
    p.add_argument("--json", action="store_true")
    args = p.parse_args()
    data = result(args.threshold, args.logs)
    if args.logs:
        print("Both transcripts agree with the printed tables.", file=sys.stderr)
    if args.json:
        print(json.dumps(data, indent=2, sort_keys=True))
        return
    print(data["status"])
    print("Eigenvector costs", *data["eigen_cost_by_class"])
    print("Maximum slope below", RATE)
    print("Finite rotations give at most", data["finite_upper"])
    print("Differentiated rotations give at most", data["upper"])
    print("Upper endpoint rounded up", data["upper_rounded_up"])
    print("Gap strictly between", *data["gap_outward_decimal"])
    for item in data["comparisons"]:
        print(item["threshold"], item["value"])


if __name__ == "__main__":
    main()
