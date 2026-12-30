"""Rational data, integer vectors and strict JSON records."""

import json
import os
import re
import sys
from fractions import Fraction as Q
from math import gcd
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pairs(items):
    answer = dict(items)
    need(len(answer) == len(items), "repeated key")
    return answer


def reject_float(value):
    raise ValueError("use integers or quoted fractions")


def read(file):
    return decode(Path(file).read_bytes())


def decode(data):
    return json.loads(
        data.decode("utf-8"),
        object_pairs_hook=pairs,
        parse_float=reject_float,
        parse_constant=reject_float,
    )


def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"


def vector(obj, r):
    need(
        type(obj) is list and len(obj) == r and all(type(i) is int for i in obj),
        "integer vector",
    )
    return tuple(obj)


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def minus(a):
    return tuple(-v for v in a)


def unit(r, i):
    return tuple(int(j == i) for j in range(r))


def point(pair):
    n, d = vector(pair, 2)
    need(
        d > 0 and abs(n) <= d and gcd(n, d) == 1, "a reduced point in the interval is required"
    )
    return Q(n, d)


def reduced_basis(order):
    """Pivot by the first available coordinate. Used only on equality paths."""
    basis = {}
    for a in order:
        row = list(a)
        for j in range(len(row)):
            if row[j] == 0:
                continue
            if j not in basis:
                basis[j] = row
                break
            prev = basis[j]
            row = [x * prev[j] - y * row[j] for x, y in zip(row, prev, strict=True)]
            scale = gcd(*row)
            if scale > 1:
                row = [x // scale for x in row]
    return basis


def coordinate(value):
    """Allow integer or quoted integer, fraction or ordinary decimal coordinates."""
    if type(value) is int:
        return Q(value)
    need(
        type(value) is str
        and value.isascii()
        and value
        and len(value) <= 16384
        and (
            match := re.fullmatch(
                r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:[.][0-9]*)?|[.][0-9]+)(?:[eE]([+-]?[0-9]{1,4}))?)",
                value,
            )
        )
        and abs(int(match.group(1) or 0)) <= 4096,
        "use quoted ordinary decimals or fractions",
    )
    try:
        return Q(value)
    except ZeroDivisionError as err:
        raise ValueError("zero coordinate denominator") from err


def cli_limits():
    # Keep a finite bound when allowing long decimal integers, including
    # dyadic probe denominators. An explicit interpreter limit takes priority.
    if "int_max_str_digits" not in sys._xoptions and "PYTHONINTMAXSTRDIGITS" not in os.environ:
        sys.set_int_max_str_digits(16384)


def report_text(report):
    """Check both ways before replacing a usable checkpoint."""
    try:
        data = dump(report)
        need(decode(data.encode("utf-8")) == report, "report cannot round-trip")
    except ValueError as error:
        raise ValueError(
            "Report cannot be encoded and reread at the current integer limit. "
            "For trusted data retry with a larger finite setting such as "
            "python3 -X int_max_str_digits=32768 before the script path. "
            "Use --resume with the solver if a checkpoint exists."
        ) from error
    return data
