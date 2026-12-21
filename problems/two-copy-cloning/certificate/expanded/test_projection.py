#!/usr/bin/env python3
"""Cross-check signs, projection weights and rejection paths on small inputs."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from random import Random
from runpy import run_path

HERE = Path(__file__).resolve().parent
P = run_path(str(HERE / "projection.py"))
A = run_path(str(HERE / "finite.py"))
V = P["V"]
rng = Random(3127)


def rejects(label, fn, *args):
    try:
        with redirect_stdout(StringIO()):
            fn(*args)
    except ValueError as e:
        assert str(e) == label, e
        print("Rejected", label)
    else:
        raise AssertionError(label)


def random_weights():
    def matrix(n, m, bound):
        return [[rng.randint(-bound, bound) for _ in range(m)] for _ in range(n)]

    for n in (1, 2, 3, 6, 7, 13):
        for m in sorted({1, (n+1)//2, n}):
            for hi in (0, 10, 1 << 93):
                f = matrix(n, n, hi)
                d = [(rng.randint(-hi, hi), i+1) for i in range(n)]
                keep = sorted(rng.sample(range(n), m))
                t = matrix(n, m, hi)
                c = matrix(m, m, hi)
                one = P["weights"](f, [x*y for x, y in d], keep, t, c)
                assert one == A["column_weights"](f, d, t, c, keep)
    print("Packed products agree with column expansions")
    rejects("packed remainder", P["unpack"], 1 << 50, 1, 5)
    rejects("integer matrix", P["weights"], [[1]], [0], [0], [[1.5]], [[1]])
    rejects("matrix dimensions", P["weights"], [[1]], [0], [0], [[0]], [[]])


def pairs():
    # Include an odd exchange sign, a boundary cancellation and a zero moment.
    specimens = [(0, (20,), (44,)), (1, (1,), (50,)), (1, (), (49,)),
                 (2, (5, 33), (19,)), (3, (9,), ()), (0, (), ())]
    seen = set()
    for r in specimens:
        for s in specimens:
            u, v = V["checked_row"](r), V["checked_row"](s)
            w, sign = V["entry"](u, v)
            k, phase = A["physical"](u[0], v[0], A["pair"](u)[::-1]+A["pair"](v))
            assert sign == phase and (not sign or k == w)
            seen.add(sign)
    assert seen == {-1, 0, 1}
    print("Physical products agree on", len(specimens)**2, "ordered pairs")


def equations():
    p = P["read"]()
    expected, slope = P["equations"](p)
    direct = Counter()
    assert A["eigen"](direct, p) == slope
    assert {t: a for t, a in direct.items() if a} == {t: b for t, b in expected.items() if b}
    print("All trial equations agree", len(p["zeros"]), len(p["eigen"]), slope)
    bad = dict(p, eigen=[((0, 1, (), ()), 2, 1)])
    rejects("orientation", P["equations"], bad)
    rejects("forbidden Pauli letter", V["checked_key"], (0, 1, (49,), ()))
    rejects("signed ledger digest", P["LEDGER"]["validate"], b"0\n")


def thresholds():
    s = P["SCALE"]
    q = P["TARGET"]*(s//10**12)
    a, b = (0, 0, (), ()), (1, 1, (), ())
    c = (0, 1, (), ())
    with redirect_stdout(StringIO()):
        assert P["compare"](Counter({a: 2*q-1, b: 2*q-1, c: 1}), 0) == q/(4*P["F"](s))
    rejects("final comparison", P["compare"], Counter({a: 2*q, b: 2*q}), 0)
    rejects("final comparison", P["compare"], Counter({a: 2*q-1, b: 2*q-1, c: -4}), 0)
    rejects("unrecognized class", P["compare"], Counter({a: 0, b: 0, (2, 1, (), ()): 2}), 0)
    rejects("final comparison", P["compare"], Counter({a: 0, b: 0}), 4*P["K"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    random_weights()
    pairs()
    equations()
    thresholds()
    print("Projection checks passed")
