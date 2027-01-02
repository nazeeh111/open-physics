"""Create or verify a balanced assignment with a universal loss saving.

The reader uses only the rows, inventory and optional continuous witnesses.
No knowledge of the allocation algorithm or the initial loss is required.
"""
import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from certify import counts, assess, witness_encoding, fraction_string
from packet_io import digest, encode, problem, read, require


def lower(t):
    """Round sqrt(t) up at denominator 4096 by one integer square root."""
    num = (1 << 24)*t.numerator
    den = t.denominator
    j = 0 if not num else 1 + isqrt((num-1)//den)
    return (1-t)*4096/(4096+j)


def validate(data, rows):
    """Recognize the two analytic sufficient conditions without replaying a deal."""
    k, n, sites = problem(data)
    counts(k, n, sites, rows)
    if k == n:
        return "singletons"
    if not min(x for x, _, _ in sites) < 0 < max(x for x, _, _ in sites):
        return "common"
    ratios = [((1-abs(x))**2+y)/((1+abs(x))**2+y) for x, y, _ in sites]
    smallest = min(ratios)
    sign = [(x > 0)-(x < 0) for x, _, _ in sites]

    def at_least_h(value):
        # value >= 1 - sqrt(smallest)
        return value >= 1 or (1-value)**2 <= smallest

    def at_most_h(value):
        return value <= 1 and (1-value)**2 >= smallest

    if n >= 2*k:
        deficit = [lower(t) for t in ratios]
        totals = {side: sum(z*c for j, z, (_, _, c) in zip(sign, deficit, sites, strict=True)
                            if j == side) for side in (-1, 1)}
        D = min(totals.values())
        value = [d*D/totals[s] if s else F(0) for s, d in zip(sign, deficit, strict=True)]
        overlap = sum(min(sum(c*v for c, v, j in zip(row, value, sign, strict=True)
                              if j == side) for side in (-1, 1)) for row in rows)
        spread = F(k*k//4, k)
        if k == 2:
            # overlap >= D - spread * max(h, 2D/3)
            slack = (D-overlap)/spread
            signed = slack <= 2*D/3 or at_most_h(slack)
            threshold = F(5, 6)+spread
            # D - spread * max(h, 2D/3) < (5/6) h
            large = not at_least_h(D/threshold) or not at_least_h((D-2*spread*D/3)*6/5)
        else:
            baseline = D-spread*D/(k+1)
            signed = at_most_h((baseline-overlap)/spread)
            large = not at_least_h(baseline/(spread+F(5, 6)))
        if signed and at_least_h(6*overlap/5):
            return "overlap"
        require(large, "neither signed nor large-deficit inequality established")

    # A maximum-size packet contains a largest deficit. Every other position
    # in it must have at least as much opposing deficit as any excluded entry.
    size = (n+k-1)//k
    for row in rows:
        if sum(row) != size:
            continue
        for side in (-1, 1):
            pivot = next((i for i, c in enumerate(row)
                          if c and sign[i] == side and ratios[i] == smallest), None)
            if pivot is None:
                continue
            scores = [r if s == -side else F(1) for s, r in zip(sign, ratios, strict=True)]
            included = max(scores[i] for i, c in enumerate(row) if c > (i == pivot))
            outside = min(scores[i] for i, c in enumerate(row) if c < sites[i][2])
            if included <= outside:
                return "opposing"
    raise ValueError("missing largest-deficit packet")


def make(data, bits):
    from guarantee import allocate
    rows, _ = allocate(data)
    record = {"version": "saving-1", "input": digest(data), "rows": rows, "norms": None}
    if bits is not None:
        result, _ = assess(data, rows, bits)
        record["norms"] = dict(format=witness_encoding(result), bits=bits, result=result)
    return record


def check(data, record):
    require(type(record) is dict and set(record) == {"version", "input", "rows", "norms"}
            and record["version"] == "saving-1" and record["input"] == digest(data),
            "wrong saving record or input")
    rows = record["rows"]
    method = validate(data, rows)
    k, n, _ = problem(data)
    out = {"verified_by": method, "theta": fraction_string(F((n-1)//k, n-1)),
           "saving": "min(7/20, theta*L)", "norms": False}
    box = record["norms"]
    if box is not None:
        require(type(box) is dict and set(box) == {"format", "bits", "result"}
                and type(box["result"]) is dict, "invalid norms")
        old = box["result"]
        points = old.get("witnesses")
        require(type(points) is list, "missing witnesses")
        if box["format"] == "ends-5":
            require(all(type(x) is str for x in points), "invalid hex witnesses")
            points = [int(x, 16) for x in points]
        new, _ = assess(data, rows, box["bits"], points)
        require(box["format"] == witness_encoding(new) and encode(old) == encode(new),
                "norm records disagree")
        out.update(norms=True, bits=box["bits"]+6, log_cost=new["log_cost"],
                   log_loss=new["log_loss"], amplitude_millionths=new["amplitude_millionths"])
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=["make", "check"])
    ap.add_argument("case")
    ap.add_argument("plan", type=Path)
    ap.add_argument("--bits", type=int, choices=range(4, 61), metavar="B",
                    help="also require continuous log bounds to B bits")
    args = ap.parse_args()
    data = read(args.case)
    if args.action == "make":
        require(not args.plan.exists(), "choose a fresh output path")
        record = make(data, args.bits)
        out = check(data, record)
        payload = encode(record)+"\n"
        with args.plan.open("x", encoding="utf-8") as f:
            f.write(payload)
    else:
        record = read(args.plan)
        out = check(data, record)
        if args.bits:
            require(out["norms"] and out["bits"] >= args.bits+6, "missing required precision")
    print(encode(out))


if __name__ == "__main__":
    main()
