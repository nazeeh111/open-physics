"""Standalone rational test of the eight-root switch. No optimization imports or logs."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import prod
from pathlib import Path

D = (-62, -56, -36, -29, 14, 44, 61, 64)
E = (0, -256, 256, 0, 0, 0, 0, 0)
A = (0, 1, 6, 7)
B = (0, 2, 5, 6)


def need(p, message):
    if not p:
        raise ValueError(message)


def slopes(t, perturb):
    return [
        Q(1 if j >= 4 else -1) + t * x + (t**3 * y if perturb else 0)
        for j, (x, y) in enumerate(zip(D, E, strict=True))
    ]


def peak(row, bits):
    # Rolle on the four simple real roots locates all critical points.
    roots = sorted(-1 / z for z in row)
    need(len(set(roots)) == 4 and -1 < roots[0] < roots[-1] < 1, "roots")

    def evaluate(x):
        return abs(prod(1 + z * x for z in row))

    def increasing(x):
        return sum(1 / (x - a) for a in roots) > 0

    lo = hi = max(evaluate(-1), evaluate(1))
    for a, b in pairwise(roots):
        for _ in range(bits):
            mid = (a + b) / 2
            if increasing(mid):
                a = mid
            else:
                b = mid
        lo = max(lo, evaluate((a + b) / 2))
        hi = max(hi, prod(max(abs(1 + z * a), abs(1 + z * b)) for z in row))
    return lo, hi


def evaluate(path, perturb):
    z = slopes(Q(1, 1024), perturb)
    if path:
        spec = json.loads(path.read_text())
        need(
            len(spec["slopes"]) == 8 and all(m == 1 for _, m in spec["slopes"]),
            "counts",
        )
        need(z == [Q(v, spec["den"]) for v, _ in spec["slopes"]], "different input")
    need(sum(z) == 0 and len(set(z)) == 8, "model")
    norm = {}
    for take in combinations(range(8), 4):
        if take[0] != 0:
            continue
        left = peak([z[i] for i in take], 55)
        right = peak([z[i] for i in range(8) if i not in take], 55)
        norm[take] = (
            abs(sum(z[i] for i in take)),
            left[0] * right[0],
            left[1] * right[1],
        )
    need(len(norm) == 35, "coverage")
    chosen = {k for k, v in norm.items() if v[0] == min(w[0] for w in norm.values())}
    need(chosen == ({A} if perturb else {A, B}), "wrong slope decision")
    need(all(norm[B][2] < v[1] for k, v in norm.items() if k != B), "not optimal")
    # Published decimal brackets K in units of 10^-12 above one.
    if perturb:
        for row, (a, b) in [(A, (10709652, 10709655)), (B, (10703662, 10703668))]:
            need(
                1 + Q(a, 10**12) <= norm[row][1] <= norm[row][2] <= 1 + Q(b, 10**12),
                ("bracket", row, float((norm[row][1] - 1) * 10**12)),
            )
    return norm


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    folder = p.parse_args().folder
    for label, flag in (("lattice-4-11", False), ("perturbed", True)):
        norm = evaluate(folder / (label + ".input.json"), flag)
        print(label, "35 continuous comparisons")
        for take in (A, B):
            s, a, b = norm[take]
            print(take, str(s), (a - 1) * 10**13 // 1, -((1 - b) * 10**13 // 1))


if __name__ == "__main__":
    main()
