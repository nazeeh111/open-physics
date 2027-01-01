"""Certify a two-thread split by grouping root occurrences by integer score.

An admissible input always gives a feasible split on a completed pass.
If an interval straddles both sides of the target, a finer score or an
explicit vector may help. --resume validates the existing proof first.
"""
from argparse import ArgumentParser
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
from tempfile import NamedTemporaryFile
import json
import os

from ratio_check import FORMAT, ident, read, report, require, rows, verify


def label(table, base):
    """Logarithms only propose the integer grouping. The checker ignores the base."""
    base = Fraction(base)
    require(base > 1, "base must exceed one")
    with localcontext() as ctx:
        ctx.prec = 70

        def log(x):
            return (Decimal(x.numerator)/x.denominator).ln()

        scale = log(base)
        require(scale > 0, "use a less finely spaced base")
        return [int((log(((1-a)**2+h)/((1+a)**2+h))/scale).to_integral_value())
                for a, h, _ in table]


def group_options(group, radix):
    ordered = sorted(group)

    def numerators(order):
        products = list(accumulate((r.numerator for r, _ in order), lambda a, b: a*b, initial=1))
        tails = list(accumulate((r.denominator for r, _ in reversed(order)),
                                lambda a, b: a*b, initial=1))[::-1]
        code = list(accumulate((radix[i] for _, i in order), initial=0))
        return [(x*y, u) for x, y, u in zip(products, tails, code, strict=True)]

    return list(zip(numerators(ordered), numerators(ordered[::-1]), strict=True))


def propose(table, scores, state_limit=200000):
    require(type(scores) is list and len(scores) == len(table)
            and all(type(w) is int and abs(w) <= 10**9 for w in scores), "invalid score")
    groups = defaultdict(list)
    radix, size, A, B, n = [], 1, 1, 1, 0
    for i, ((a, h, m), score) in enumerate(zip(table, scores, strict=True)):
        r = ((1-a)**2+h)/((1+a)**2+h)
        groups[score].extend([(r, i)]*m)
        A *= r.numerator**m
        B *= r.denominator**m
        radix.append(size)
        size *= m+1
        n += m
    q = n//2
    remaining = n
    # For any fixed number taken in this group, products are minimized
    # by an initial segment of the ratios and maximized by a final one.
    states = {(0, 0): (1, 0, 1, 0)}
    for score in sorted(groups):
        group = groups[score]
        opts = group_options(group, radix)
        remaining -= len(group)
        after = {}
        for (k, weight), (lo, lcode, hi, hcode) in states.items():
            for j in range(max(0, q-remaining-k), min(q-k, len(group))+1):
                (mn, small), (mx, big) = opts[j]
                key = k+j, weight+j*score
                old = after.get(key)
                low = lo*mn
                high = hi*mx
                if old is None:
                    require(len(after) < state_limit, "constructor state budget")
                    after[key] = low, lcode+small, high, hcode+big
                else:
                    after[key] = (*((low, lcode+small) if low < old[0] else old[:2]),
                                  *((high, hcode+big) if high > old[2] else old[2:]))
        states = after
    require(states, "no admissible split")

    def loss(value):
        if value < min(A, B):
            return Fraction(min(A, B), value)
        if value > max(A, B):
            return Fraction(value, max(A, B))
        return Fraction(1)

    best, code = min((loss(x), c) for l, a, u, b in states.values()
                     for x, c in ((l, a), (u, b)))
    lower = min(Fraction(1) if l <= max(A, B) and u >= min(A, B)
                else min(loss(l), loss(u)) for l, _, u, _ in states.values())
    take = [(code//unit) % (m+1) for unit, (_, _, m) in zip(radix, table, strict=True)]
    return take, lower, best


def construct(doc, scores, state_limit=200000, incumbent=None):
    table = rows(doc)
    take, lower, best = propose(table, scores, state_limit)
    if incumbent is not None:
        old = verify(doc, incumbent, state_limit)
        if old["upper_squared"] <= best:
            take = incumbent["take"]
            best = old["upper_squared"]
        if old["lower_squared"] >= lower:
            scores = incumbent["scores"]
            lower = old["lower_squared"]
    result = {"format": FORMAT, "input": ident(doc), "scores": scores,
              "take": take, "exact": best == lower}
    check = verify(doc, result, state_limit)
    require(check["upper_squared"] == best and check["lower_squared"] == lower,
            "independent interval replay disagrees")
    return result, check


def write_checked(doc, dest, bases, explicit=None, resume=False, state_limit=200000):
    """Each completed score pass is an atomic checkpoint. Use a single writer."""
    path = Path(dest)
    original = path.read_bytes() if path.exists() else None
    require((original is not None) == resume, "use --resume exactly for an existing file")
    incumbent = None
    if resume:
        incumbent = read(path)
        old = verify(doc, incumbent, state_limit)
        if old["exact"]:
            return old
    table = rows(doc)
    if explicit is None:
        require(bases, "request at least one score pass")
    vectors = (label(table, b) for b in bases) if explicit is None else [explicit]
    for vec in vectors:
        incumbent, check = construct(doc, vec, state_limit, incumbent)
        payload = (json.dumps(incumbent, separators=(",", ":"), sort_keys=True)+"\n").encode()
        with NamedTemporaryFile(dir=path.parent, delete=False, prefix=".ratio-") as f:
            temp = Path(f.name)
            f.write(payload)
        try:
            require((path.read_bytes() if path.exists() else None) == original,
                    "certificate changed during search")
            if original is None:
                os.link(temp, path)
            else:
                os.replace(temp, path)
        finally:
            temp.unlink(missing_ok=True)
        original = payload
        if check["exact"]:
            break
    return check


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("output")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--base", action="append", help="rational >1, repeat for refinement")
    choice.add_argument("--scores", type=Path, help="JSON array of integers in input order")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--state-limit", type=int, default=200000)
    args = parser.parse_args()
    doc = read(args.input)
    hints = None
    if args.scores is not None:
        hints = read(args.scores)
        if type(hints) is not list:
            parser.error("--scores must contain a JSON array")
    verdict = write_checked(doc, args.output, args.base or ["11/10", "101/100"],
                            hints,
                            args.resume, args.state_limit)
    print(json.dumps(report(verdict), sort_keys=True))
    if not verdict["exact"]:
        raise SystemExit(3)
