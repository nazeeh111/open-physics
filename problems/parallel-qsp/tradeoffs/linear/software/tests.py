"""Boundary, exact arithmetical, and deliberate rejection tests."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import make
import verify


def rejected(fn, *args):
    try:
        fn(*args)
    except (ArithmeticError, OSError, ValueError, RecursionError):
        return
    raise RuntimeError("altered record was accepted")


def negative():
    count = 0

    def mutate(path, t):
        nonlocal count
        item = deepcopy(valid)
        ptr = item
        for part in path[:-1]:
            ptr = ptr[part]
        ptr[path[-1]] = t
        rejected(verify.check, item)
        count += 1

    valid = make.create(5, F(1, 5))
    filt = valid["filter"]
    unit = 1 << valid["bits"]
    for key, value in [
        ("scheme", "other"),
        ("width", True),
        ("width", 1),
        ("width", 65),
        ("width", 6),
        ("error", [2, 10]),
        ("error", [0, 1]),
        ("error", [-1, 5]),
        ("error", [1, 6]),
        ("error", [1, 2]),
        ("error", [2, 1]),
        ("error", [1, 0]),
        ("bits", 63),
        ("bits", 2001),
        ("u", valid["u"] - 1),
        ("u", unit),
        ("u", False),
        ("u", -1),
        ("cosine", []),
        ("cosine", list(reversed(valid["cosine"]))),
        ("cosine", [1, 1]),
        ("gain64", [0, 1]),
        ("gain64", [1, 8]),
        ("filter", None),
        ("extra", 1),
    ]:
        mutate([key], value)
    for mode, bad in [
        ("gain", 0),
        ("gain", 1),
        ("gain", filt["gain"] * 2),
        ("rows", filt["rows"][:-1]),
        ("rows", filt["rows"] * 2),
        ("malformed", 44),
    ]:
        mutate(["filter", mode], bad)
    for index in range(5):
        for arr in (
            [0, 0, 0],
            [0, 0, 1],
            [unit, 0, 1],
            [0, -unit - 1, 0],
            [0, False, 0],
            [0, 1],
        ):
            mutate(["filter", "rows", index], arr)
    for j in (0, 1):
        mutate(["cosine", j], valid["cosine"][j] + 1)
        mutate(["gain64", j], valid["gain64"][j] + 4)
    rejected(verify.check, valid, 7, F(1, 5))
    rejected(verify.check, valid, 5, F(1, 4))
    rejected(verify.check, valid, True, F(1, 5))
    count += 3
    for raw in (
        '{"width":4,"width":5}',
        '{"a":1e2}',
        '{"a":NaN}',
        '{"a":Infinity}',
        '{"a":' + "1" * 801 + "}",
        "x" * 524289,
    ):
        with TemporaryDirectory(ignore_cleanup_errors=True) as folder:
            file = Path(folder) / "case.json"
            file.write_text(raw, encoding="ascii")
            rejected(verify.read, file)
            count += 1
    print(count, "invalid records or parameter bindings rejected")


def target(k, x):
    a, b = F(1), x
    for _ in range(1, k):
        a, b = b, 2 * x * b - a
    return b * b


def exercise():
    tested = 0
    width_tests = 0
    for k in range(2, 65):
        obj = make.create(k, F(0))
        verify.check(obj, k, F(0))
        width_tests += 1
    print(width_tests, "widths with algebraic zero-error certificates")
    for k, d in product(
        (2, 3, 4, 7, 8, 10, 16), [F(1, 5), F(1, 2**100), F(1, 2) - F(1, 2**100)]
    ):
        obj = make.create(k, d)
        info = verify.check(obj, k, d)
        unit = 1 << obj["bits"]
        for x in (F(-1), F(-1, 2), F(0), F(1, 3), F(3, 4), F(1)):
            y = F(obj["filter"]["gain"], unit)
            for a, b, c in obj["filter"]["rows"]:
                p = ((a * x + b) ** 2 + c * c) / (unit * unit)
                verify.require(0 <= p <= 1, "slot range")
                y *= p
            verify.require(abs(y - target(k, x)) <= info["error_bound"] <= d, "response bound")
            tested += 1
    print(tested, "direct rational evaluations of the rounded responses")
    for d in (F(1, 2), F(3, 5), F(1)):
        obj = make.create(5, d)
        check = verify.check(obj, 5, d)
        verify.require(check["gain"] == 1 - d, "constant regime")
        obj["constant"] = [1, 3]
        rejected(verify.check, obj)
    for s in ("NaN", "-0.1", "2", "1/0", "1e-12", "0x01", "1/0x02", "2/1", "0." + ("1" * 550)):
        rejected(make.error_input, s)
        rejected(verify.request, s)
    print("Constant cases and CLI error syntax checked.")


def write_once():
    with TemporaryDirectory(ignore_cleanup_errors=True) as folder:
        f = Path(folder) / "immutable.json"
        make.save(f, make.create(3, F(1, 2)))
        original = f.read_bytes()
        rejected(make.save, f, make.create(3, F(0)))
        verify.require(f.read_bytes() == original, "file was replaced")
    print("An existing record survives a second write attempt unchanged.")


if __name__ == "__main__":
    negative()
    exercise()
    write_once()
