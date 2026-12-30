"""Check the batching, error rejection and exact packing subclaims.
Run with python3 -BSuO arithmetic.py.
"""

import sys
from collections import Counter
from copy import deepcopy
from io import BytesIO
from pathlib import Path
from random import Random
from types import SimpleNamespace

import universal as sol


def need(p, *ctx):
    if not p:
        raise ArithmeticError(*ctx)


def tracing():
    # The trace records the determinant at the top of each iteration.
    src = Path(sol.__file__).read_text().splitlines()
    line = next(
        i for i, s in enumerate(src, 1) if s.startswith("        require(min(a, b, x, y, z)")
    )
    runs = []

    def hook(frame, event, arg):
        if frame.f_code is sol.solve.__code__ and event == "line" and frame.f_lineno == line:
            g = frame.f_locals
            runs.append(tuple(g[s] for s in ("D", "x", "y", "a", "b", "z", "p", "t", "r")))
        return hook

    rng = Random(3341)
    examples = []
    for b in (1, 2, 7, 16, 65, 128, 250, 512, 1024, 2048):
        q = 2**b
        examples.extend([(q + 2, 2, 2, q), (q + 2, q, 2, q)])
        for _ in range(6):
            k = 1 + rng.randrange(q)
            n = rng.randrange(1, k * q + 1)
            m = rng.randrange(n + 1)
            examples.append((n, m, k, q))
    fib, prev = 2, 1
    for j in range(207):
        fib, prev = fib + prev, fib
        if not j % 10:
            examples.append((fib, prev, 2, fib + 1))
    maximum = 0
    for n, m, k, q in examples:
        runs.clear()
        old = sys.gettrace()
        try:
            sys.settrace(hook)
            sol.solve(n, m, k, q)
        finally:
            sys.settrace(old)
        need(runs and runs[0][0] == q)
        for a, b in zip(runs, runs[1:]):
            need(a[0] > b[0] >= 1)
        for a, b in zip(runs, runs[2:]):
            need(a[0] >= 2 * b[0], n, m, k, q, a, b)
        maximum = max(maximum, len(runs))
        need(len(runs) <= 2 * q.bit_length() + 1)
    print("Trace with exact halving tests", len(examples), "longest iteration count", maximum)


def reject(call, *args):
    try:
        call(*args)
    except ValueError:
        return 1
    raise ArithmeticError("accepted malformed request")


def mutations():
    cases = 0
    for q, k, m in [(1, 2, 1), (5, 7, 9), (9, 10, 28), (8, 20, 3), (100, 14, 1)]:
        n = min(72, q * k)
        report = sol.solve(n, m, k, q)
        for field in ("triangle", "rows"):
            for i, t in enumerate(report[field]):
                for j, a in enumerate(t):
                    for v in (None, "0", True, False, 0.0, [], {}, -1):
                        altered = deepcopy(report)
                        altered[field][i][j] = v
                        cases += reject(sol.verify, n, m, k, q, altered)
        for key, value in (("junk", 1), ("rows", []), ("triangle", [])):
            cases += reject(sol.verify, n, m, k, q, {**report, key: value})
        cases += reject(sol.verify, n + 1, m, k, q, report)
        cases += reject(sol.verify, n, m, k + 1, q, report)
        for raw in [b'{"rows":[],"rows":[1]}', b"\x80\x07", b" " * 131073]:
            old = sys.stdin
            try:
                sys.stdin = SimpleNamespace(buffer=BytesIO(raw))
                cases += reject(sol.read_certificate, "-")
            finally:
                sys.stdin = old
    for inputs in (
        (0, 0, 1, 1),
        (1, 2, 1, 1),
        (1, 1, True, 1),
        (1, 1, 1, False),
        (1, -1, 1, 1),
    ):
        cases += reject(sol.solve, *inputs)
    print("Rejected malformed API, inventory and file cases", cases)


def packing():
    # Positive non-integer approximants are unnecessary for this
    # homogeneous test. Work with charges scaled by m0.
    totals = Counter()
    largest = (0, 1)
    for n in range(3, 54):
        for M in range(2, n):
            for l in range(1, M // 2 + 1):
                for A, B in ((1, 1), (1, 4), (3, 5)):
                    best = None
                    for s in range(1, n // 2 + 1):
                        r, t = (s * M) % n, (s * l) % n
                        h = min(
                            max(abs(A * x), abs(B * y), abs(A * x + B * y))
                            for x in (r, r - n)
                            for y in (t, t - n)
                        )
                        if best is None or h < best:
                            best = h
                    need(3 * best * best <= 4 * A * B * n, n, M, l, A, B, best)
                    totals[A, B] += 1
                    if 3 * best * best * largest[1] > 4 * A * B * n * largest[0]:
                        largest = (3 * best * best, 4 * A * B * n)
    print("Finite torus packings", sum(totals.values()), "largest squared ratio", largest)


if __name__ == "__main__":
    tracing()
    mutations()
    packing()
