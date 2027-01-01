"""Independent verifier for balanced endpoint allocations.

Use exact integer arithmetic for all dynamic states.  No solver imports.
The input shape matches lift_check.py.  The integer scores are proof
hints and are never assumed to approximate a logarithm.
"""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
import json

FORMAT = "end-ratio-1"


def require(test, name):
    if not test:
        raise ValueError(name)


def pairs(items):
    d = dict(items)
    require(len(d) == len(items), "duplicate key")
    return d


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=pairs)


def ident(doc):
    return sha256(json.dumps(doc, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def rational(x):
    require(type(x) in (int, str), "expected integer or rational string")
    return Fraction(x)


def rows(doc):
    require(type(doc) is dict and set(doc) == {"k", "types"} and
            type(doc["k"]) is int and doc["k"] == 2, "two threads")
    require(type(doc["types"]) is list and doc["types"], "nonempty inventory")
    result = []
    for t in doc["types"]:
        require(type(t) is list and len(t) == 3, "type must be [a, height_squared, count]")
        a, h = map(rational, t[:2])
        count = t[-1]
        require(h >= 0 and type(count) is int and count > 0, "height or count")
        c = 1 + a*a + h
        require(c >= 4*a*a + 2*abs(a), "outside harmonic-mean test")
        result.append((a, h, count))
    require(len({r[:2] for r in result}) == len(result), "combine repeated types")
    require(2 <= sum(t[2] for t in result) <= 4096, "supported amplitude degrees 2..4096")
    return result


def endpoints(table, take):
    return tuple(prod((((x-a)**2+h)**count for (a, h, _), count
                       in zip(table, take, strict=True)), start=Fraction(1)) for x in (-1, 1))


def evaluate(table, take):
    m = [t[2] for t in table]
    left = endpoints(table, take)
    right = endpoints(table, [c-i for i, c in zip(take, m, strict=True)])
    whole = endpoints(table, m)
    require(tuple(a*b for a, b in zip(left, right, strict=True)) == whole, "factor identity")
    return max(left)*max(right)/max(whole)


def bounds(table, scores, state_limit):
    """Enclose all attainable endpoint quotients in each bucket.

    A prefix of the occurrences has a common denominator even across
    different chosen sizes. Numerators multiply by the ratio numerator
    on inclusion and the denominator on exclusion. Only reachable keys
    appear. The order and representation differ from the constructor.
    """
    seq = []
    for row, j in zip(table, scores, strict=True):
        a, h, m = row
        ratio = ((1-a)**2+h)/((1+a)**2+h)
        seq.extend([(ratio.numerator, ratio.denominator, j)]*m)
    n = len(seq)
    q = n//2
    states = {(0, 0): (1, 1)}
    transitions = 0
    largest = 1
    A = B = 1
    for depth, (a, b, v) in enumerate(reversed(seq), 1):
        nxt = {}
        A *= a
        B *= b
        for (k, price), (lo, hi) in states.items():
            for chosen, factor in ((1, a), (0, b)):
                if not q-(n-depth) <= k+chosen <= q:
                    continue
                key = k+chosen, price+chosen*v
                l, u = factor*lo, factor*hi
                transitions += 1
                if key in nxt:
                    old = nxt[key]
                    nxt[key] = min(l, old[0]), max(u, old[1])
                else:
                    require(len(nxt) < state_limit, "verification state budget")
                    nxt[key] = l, u
        states = nxt
        largest = max(largest, len(states))
    require(states and all(k == q for k, _ in states), "infeasible cardinality")
    # For a bucket interval [l/B,u/B] and the whole A/B the normalized
    # squared cost is max(1, X/max(1,A/B), min(1,A/B)/X).
    lower = min(max(Fraction(1), Fraction(l, max(A, B)), Fraction(min(A, B), u))
                for l, u in states.values())
    return lower, len(states), largest, transitions


def verify(doc, claim, state_limit=200000):
    table = rows(doc)
    require(type(claim) is dict and set(claim) ==
            {"format", "input", "take", "scores", "exact"}, "certificate fields")
    require(claim["format"] == FORMAT and claim["input"] == ident(doc), "wrong instance")
    x = claim["take"]
    n = sum(t[2] for t in table)
    require(type(x) is list and len(x) == len(table), "count vector")
    require(all(type(i) is int and 0 <= i <= m for i, (_, _, m) in
                zip(x, table, strict=True)) and sum(x) == n//2, "degree or capacity")
    scores = claim["scores"]
    require(type(scores) is list and len(scores) == len(table) and
            all(type(j) is int and abs(j) <= 10**9 for j in scores), "proof scores")
    hi = evaluate(table, x)
    lo, cells, width, steps = bounds(table, scores, state_limit)
    require(1 <= lo <= hi, "inconsistent interval")
    require(claim["exact"] is (lo == hi), "wrong exact flag")
    return {"lower_squared": lo, "upper_squared": hi, "exact": lo == hi,
            "degree": n, "buckets": cells, "peak_states": width, "transitions": steps}


def report(result):
    return {k: ([hex(v.numerator), hex(v.denominator)] if isinstance(v, Fraction) else v)
            for k, v in result.items()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("certificate")
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--state-limit", type=int, default=200000)
    args = parser.parse_args()
    verdict = verify(read(args.input), read(args.certificate), args.state_limit)
    print(json.dumps(report(verdict), sort_keys=True))
    if args.exact and not verdict["exact"]:
        raise SystemExit(4)
