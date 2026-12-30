"""Exact game-independent verification of rational primal and dual bounds."""

from fractions import Fraction as Q
from math import lcm


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pivot_test(matrix):
    """Fraction-free Schur complements. Check a zero diagonal before skipping it."""
    n = len(matrix)
    den = lcm(*(x.denominator for row in matrix for x in row))
    a = [[x.numerator * (den // x.denominator) for x in row] for row in matrix]
    prev = 1
    for k in range(n):
        d = a[k][k]
        if d < 0:
            return False
        if d == 0:
            if any(a[k][j] for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            for j in range(i, n):
                t, rem = divmod(d * a[i][j] - a[k][i] * a[k][j], prev)
                require(rem == 0, "internal inexact Schur step")
                a[i][j] = t
        prev = d
    return True


def matrix(block, point):
    size, rows = block
    result = [[0] * size for _ in range(size)]
    for j in range(size):
        for i in range(j + 1):
            val = sum(v * point[k] for k, v in rows[j * (j + 1) // 2 + i].items())
            result[i][j] = result[j][i] = val
    return result


def failure(model, point):
    require(len(point) == len(model.center) and point[0] == 1, "invalid affine vector")
    for name, block in zip(model.names, model.blocks, strict=True):
        if not pivot_test(matrix(block, point)):
            return name
    return None


def dual(model, roots):
    """Every integer array gives a PSD multiplier L L*. Bound free-coordinate errors too."""
    require(type(roots) is list and len(roots) == len(model.blocks), "wrong dual block count")
    v = [0] * len(model.center)
    for (n, rows), root in zip(model.blocks, roots, strict=True):
        require(
            type(root) is list
            and len(root) == n
            and all(
                type(r) is list and len(r) == n and all(type(x) is int for x in r) for r in root
            ),
            "bad dual square",
        )
        for j in range(n):
            for i in range(j + 1):
                m = (1 if i == j else 2) * sum(a * b for a, b in zip(root[i], root[j]))
                if m:
                    for k, t in rows[j * (j + 1) // 2 + i].items():
                        v[k] += t * m
    # Each free real coordinate has magnitude at most 2. This bound is
    # needed even when the optimizer's residual looks negligible.
    require(v[1] < 0, "dual has no negative visibility coefficient")
    return Q(v[0] + 2 * sum(abs(z) for z in v[2:]), -v[1])


def verify(model, proof):
    require(
        type(proof) is dict and set(proof) == {"scale", "point", "squares"},
        "bad certificate fields",
    )
    p, d = proof["point"], proof["scale"]
    require(type(d) is int and d > 0, "expected positive integer scale")
    require(type(p) is list and all(type(v) is int for v in p), "expected an integer vector")
    point = [Q(v, d) for v in p]
    bad = failure(model, point)
    require(bad is None, f"primal fails at {bad}")
    upper = Q(1) if proof["squares"] is None else min(Q(1), dual(model, proof["squares"]))
    require(point[1] <= upper, "inconsistent visibility bounds")
    return point[1], upper
