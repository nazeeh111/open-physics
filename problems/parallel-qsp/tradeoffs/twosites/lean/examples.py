"""Exact two-site benchmark and certificate replay. Requires Python 3.10+.

Every reported decimal interval is rounded outward with integer arithmetic.
The proof connecting the scalar signs to continuous costs is in TwoSites.lean.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def optimal_plan(r, s, k, q):
    """Minimize the sum of positive excesses. Empty rows cost zero."""
    require(all(type(x) is int for x in (r, s, k, q)), "expected integer counts")
    require(min(r, s, k, q) > 0 and r + s <= k * q, "invalid counts or cap")

    @cache
    def visit(j, left, right):
        if j == 0:
            require(left == right == 0, "unfilled table")
            return 0, ()
        best = None
        needed = max(0, left + right - (j - 1) * q)
        for u in range(max(0, needed - right), min(left, q) + 1):
            for v in range(max(0, needed - u), min(q - u, right) + 1):
                cost, rows = visit(j - 1, left - u, right - v)
                entry = (cost + max(s * u - r * v, 0), ((u, v),) + rows)
                if best is None or entry < best:
                    best = entry
        require(best is not None, "unreachable state")
        return best

    return visit(k, r, s)


def test_sign(r, s, a, b):
    """Test the tuning polynomial at a/b after clearing b^((r+s)^2)."""
    n = r + s
    return (n**n * (a * b)**(r * s) * (b**r + a**r)**r * (b**s + a**s)**s
            - r**r * s**s * (b**n - a**n)**n)


def bracket(r, s, bits):
    denominator = 1 << bits
    low, high = 0, denominator
    while high - low > 1:
        mid = (low + high) // 2
        if test_sign(r, s, mid, denominator) <= 0:
            low = mid
        else:
            high = mid
    require(low > 0 and high < denominator, "increase the number of bisections")
    return low, high, denominator


def scaled_interval(loss, low, high, den, digits):
    """Invert after exponentiation, so the upper root bounds the cost below."""
    numerator = 10**digits * den**loss
    return numerator // high**loss, -(-numerator // low**loss)


def render(value, digits):
    whole, decimal = divmod(value, 10**digits)
    return f"{whole}.{decimal:0{digits}d}"


def certificate(r, s, k, q, bits=56, digits=10):
    loss, rows = optimal_plan(r, s, k, q)
    low, high, den = bracket(r, s, bits)
    a, b = scaled_interval(loss, low, high, den, digits)
    return {
        "r": r, "s": s, "slots": k, "cap": q, "loss": loss,
        "plan": [list(row) for row in rows],
        "root_bracket": [low, high, den],
        "cost_interval": [render(a, digits), render(b, digits)]
    }


def verify(entry):
    """Check a reported interval and its witness using independent identities."""
    r, s, k, q, loss = (entry[key] for key in ("r", "s", "slots", "cap", "loss"))
    rows = entry["plan"]
    require(type(loss) is int and loss >= 0, "expected integer loss")
    require(type(rows) is list and all(type(row) is list and len(row) == 2 and
            all(type(v) is int for v in row) for row in rows), "expected integer rows")
    require(len(rows) == k and all(min(u, v) >= 0 and u + v <= q for u, v in rows),
            "invalid row")
    require(sum(u for u, _ in rows) == r and sum(v for _, v in rows) == s, "wrong totals")
    require(sum(abs(s * u - r * v) for u, v in rows) == 2 * loss, "wrong excess")
    require(sum(min(s * u, r * v) for u, v in rows) + loss == r * s, "balance failed")
    require(loss == optimal_plan(r, s, k, q)[0], "suboptimal plan")
    if r + s == k * q:
        require(loss == q * (r % k) * (k - r % k), "saturation mismatch")
    if r <= k and r * q <= r + s:
        require(loss == r * (r + s - r * q), "small-count mismatch")
    low, high, den = entry["root_bracket"]
    require(all(type(x) is int for x in (low, high, den)), "expected integer bracket")
    require(0 < low < high < den, "invalid bracket")
    for value, direction in [(low, -1), (high, 1)]:
        z = Fraction(value, den)
        x = Fraction(r, r+s)
        # Direct rational substitution in the original, normalized equation.
        a = x * (1 - z**s * z**r) / (1 + z**r)
        b = (1 - x) * (1 - z**s * z**r) / (1 + z**s)
        require(direction * (z**(r*s) - a**r * b**s) >= 0, "wrong sign")
    require(all(type(x) is str for x in entry["cost_interval"]), "exact strings required")
    a, b = map(Fraction, entry["cost_interval"])
    require(a <= Fraction(den, high)**loss <= Fraction(den, low)**loss <= b,
            "cost interval rounded inward")


def exhaustive():
    """Group all ordered row tuples by their two totals, then compare the DP."""
    assignments = cases = checks = 0
    for k in range(2, 5):
        for q in range(1, 5):
            pool = [(a, b) for a in range(q + 1) for b in range(q + 1 - a)]
            best = {}
            for rows in product(pool, repeat=k):
                assignments += 1
                r = sum(u for u, _ in rows)
                s = sum(v for _, v in rows)
                if not r or not s:
                    continue
                value = sum(abs(s*u-r*v) for u, v in rows)
                best[r, s] = min(best.get((r, s), value), value)
            for (r, s), twice_loss in best.items():
                loss, _ = optimal_plan(r, s, k, q)
                require(2 * loss == twice_loss, (r, s, k, q))
                cases += 1
                if r+s == k*q:
                    require(loss == q * (r % k) * (k - r % k), "saturated case")
                    checks += 1
    return {"ordered_row_tuples": assignments, "positive_count_cases": cases,
            "saturation_checks": checks}


def envelope(k, q):
    """Compare all minority counts required by the saturated envelope theorem."""
    candidates = [certificate(m, k*q - m, k, q) for m in range(1, k//2 + 1)]
    for entry in candidates:
        verify(entry)
    winner = max(candidates, key=lambda row: Fraction(row["cost_interval"][0]))
    low = Fraction(winner["cost_interval"][0])
    require(all(row == winner or Fraction(row["cost_interval"][1]) < low
                for row in candidates), "unresolved maximum")
    return {"slots": k, "cap": q, "maximizing_minority_count": winner["r"],
            "candidates": candidates}


def report():
    cases = [(1, 1, 2, 1), (1, 5, 3, 2), (2, 3, 3, 2),
             (4, 4, 3, 3), (5, 5, 3, 4), (5, 7, 3, 4)]
    examples = [certificate(*case) for case in cases]
    for entry in examples:
        verify(entry)
    for change in ({"loss": 0}, {"root_bracket": [1, 2, 3]},
                   {"cost_interval": ["1", "2"]}, {"plan": [[0, 0]]}):
        bad = {**examples[0], **change}
        try:
            verify(bad)
        except ValueError:
            continue
        raise ValueError("malformed certificate accepted")
    return {"exhaustive": exhaustive(), "examples": examples,
            "saturated_envelopes": [envelope(4, 16), envelope(8, 4), envelope(10, 4)],
            "rejected_mutations": 4}


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--check", type=Path, help="require equality with an existing report")
    args = ap.parse_args()
    result = report()
    if args.check is not None:
        require(args.check.read_bytes() == (json.dumps(result, sort_keys=True, indent=2)
                + "\n").encode(), "report differs from the regenerated JSON")
        print("Verified all examples, envelopes, exhaustive instances and rejections.")
    else:
        print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
