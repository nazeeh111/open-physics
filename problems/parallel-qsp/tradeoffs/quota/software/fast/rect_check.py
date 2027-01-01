"""Replay an enclosure of the best strict single-quota lower bound.

The checker traverses the saved interval and square covers. It recomputes
their upper bounds and independently minimizes both classes at the witness.
No search code is imported.
"""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path

from rect_math import (
    FULL,
    SQUARE,
    Domain,
    halves,
    integer,
    mass,
    need,
    quarters,
    rational,
)

FORMAT = "pqsp-quota-squares-1"


def encode(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False)


def fingerprint(doc):
    return sha256(encode(doc).encode()).hexdigest()


def read(path):
    def pairs(items):
        need(len(dict(items)) == len(items), "duplicate field")
        return dict(items)

    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs)


def point(value):
    x = rational(value)
    need(-1 <= x <= 1, "point outside interval")
    return x


def leaves(tree, whole, bound=None):
    """A plus means split. Dots are leaves. Nothing may be skipped."""
    need(type(tree) is str and tree, "empty cover")
    start, children, arity = (FULL, halves, 2) if whole else (SQUARE, quarters, 4)
    stack = [(1, start, None)]
    for mark in tree:
        need(stack, "trailing cover data")
        code, cell, parent = stack.pop()
        if bound is not None:
            upper = bound(cell)
            parent = upper if parent is None else min(parent, upper)
        if mark == ".":
            yield (code, cell, parent) if bound is not None else (code, cell)
        else:
            need(mark == "+", "unknown cover instruction")
            child = children(cell)
            stack.extend((arity * code + j, child[j], parent) for j in range(arity - 1, -1, -1))
    need(not stack, "incomplete cover")


def witness(D, raw):
    if raw is None:
        return F(0)
    need(type(raw) is list and len(raw) == 3 and type(raw[2]) is list, "witness fields")
    x, y = map(point, raw[:2])
    ids = raw[2]
    group = frozenset(integer(i, 0, len(D.counts) - 1) for i in ids)
    need(len(group) == len(ids), "duplicate group site")
    g = sum(D.counts[i] for i in group)
    need(g % 2 and 1 <= g < 2 * D.m, "odd group size")
    a = D.values(x.numerator, x.denominator)
    b = D.values(y.numerator, y.denominator)
    need(min(a + b) > 0, "witness at a real zero")

    def minimize(u, v, selected, limit):
        row = [0] * len(D.counts)
        left = D.m
        for i in sorted(range(len(row)), key=lambda j: F(u[j], v[j])):
            take = min(left, D.counts[i])
            if i in selected:
                take = min(take, limit)
                limit -= take
            row[i] = take
            left -= take
        need(left == 0, "empty witness class")
        return mass(u, row) * mass(v, D.other(row))

    quota = g // 2
    x2 = x.denominator**2
    y2 = y.denominator**2
    opposite = set(range(len(D.counts))) - group
    A = F(minimize(a, b, group, quota), x2**D.m * y2 ** (D.n - D.m))
    B = F(minimize(b, a, opposite, D.m - quota - 1), y2**D.m * x2 ** (D.n - D.m))
    return min(A, B)


def analyze(low, high, attained, ceiling, bits):
    need(0 < low <= high, "empty full norm interval")
    bottom = max(F(1), attained / high)
    top = max(F(1), ceiling / low)
    need(top >= bottom, "empty normalized interval")
    decision = "strict" if bottom > 1 else "impossible" if top == 1 else "unresolved"
    accurate = top <= bottom * (1 + F(1, 1 << bits))
    return {
        "lower": bottom,
        "upper": top,
        "decision": decision,
        "accurate": accurate,
        "complete": accurate and decision != "unresolved",
    }


def verify(doc, proof):
    need(
        type(proof) is dict
        and set(proof) == {"format", "input", "bits", "peak", "probe", "line", "plane"},
        "record fields",
    )
    need(
        proof["format"] == FORMAT and proof["input"] == fingerprint(doc),
        "wrong format or input",
    )
    bits = integer(proof["bits"], 1, 128)
    D = Domain(doc)
    low = D.point(point(proof["peak"]))
    need(low > 0, "zero full norm witness")
    high = max(value for _, _, value in leaves(proof["line"], True, D.whole))
    attained = witness(D, proof["probe"])

    def cap(cell):
        return D.upper(cell, low)

    ceiling = max(value for _, _, value in leaves(proof["plane"], False, cap))
    result = analyze(low, high, attained, ceiling, bits)
    result.update(
        bits=bits, intervals=proof["line"].count("."), squares=proof["plane"].count(".")
    )
    return result


def decimal(q, upper, digits):
    scale = 10**digits
    big = q.numerator * scale * scale
    root = isqrt(big // q.denominator)
    root += upper and root * root * q.denominator < big
    return str(root // scale) + "." + str(root % scale).zfill(digits)


def summary(report):
    digits = report["bits"] // 3 + 5
    return {key: value for key, value in report.items() if key not in ("lower", "upper")} | {
        "Lambda_lo": decimal(report["lower"], False, digits),
        "Lambda_hi": decimal(report["upper"], True, digits),
    }


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--complete", action="store_true")
    p.add_argument("--decision", choices=("strict", "impossible"))
    args = p.parse_args()
    result = verify(read(args.input), read(args.proof))
    print(encode(summary(result)))
    if (args.complete and not result["complete"]) or (
        args.decision and result["decision"] != args.decision
    ):
        raise SystemExit(4)
