"""Optimize the central slope of a near-end filter and bound its true factor cost."""

import json
import os
from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from tempfile import NamedTemporaryFile

from edge_check import parse, read, require, verify


def pair(v, m):
    """Pair adjacent magnitudes without expanding any repeated type."""
    result = [t // 2 for t in m]
    for side in (1, -1):
        odd = sorted((abs(a), i) for i, a in enumerate(v) if a * side > 0 and m[i] % 2)
        require(len(odd) % 2 == 0, "odd list")
        drift = 0
        for (left, i), (right, j) in zip(odd[::2], odd[1::2], strict=True):
            if drift <= 0:
                result[j] += 1
                drift += right - left
            else:
                result[i] += 1
                drift -= right - left
        if drift < 0:
            for _, i in odd:
                result[i] = m[i] - result[i]
    return result


def bits(items, scale, smallest, q):
    """One bit per attainable sum for each cardinality. Save layers for traceback."""
    layers = [[1] + [0] * q]
    for _, a, multiplicity in items:
        prev = layers[-1]
        shift = (a - smallest) // scale
        after = prev.copy()
        for n in range(1, q + 1):
            old = prev[n - 1]
            if old:
                for c in range(1, min(multiplicity, q + 1 - n) + 1):
                    after[n - 1 + c] |= old << (shift * c)
        layers.append(after)
    return layers


def unroll(items, scale, smallest, layers, count, total):
    chosen = {}
    for j in range(len(items) - 1, -1, -1):
        idx, a, m = items[j]
        step = (a - smallest) // scale
        for c in range(min(count, m) + 1):
            r = total - c * step
            if r >= 0 and (layers[j][count - c] >> r) & 1:
                chosen[idx] = c
                total, count = r, count - c
                break
        else:
            raise ArithmeticError("unreachable traceback")
    require(count == total == 0, "incomplete traceback")
    return chosen


def closest(word, target):
    # No shift by an enormous negative or positive target is needed.
    if target < 0:
        yield (word & -word).bit_length() - 1
    elif target >= word.bit_length():
        yield word.bit_length() - 1
    else:
        low = word & ((1 << (target + 1)) - 1)
        high = (word >> (target + 1)) << (target + 1)
        if low:
            yield low.bit_length() - 1
        if high:
            yield (high & -high).bit_length() - 1


def optimize(v, m, q, bit_limit=100000000):
    """Choose k positives and leave k negatives out. Complementation allows k <= q/2."""
    groups = [
        sorted((i, abs(a), m[i]) for i, a in enumerate(v) if sign * a > 0)
        for sign in (1, -1)
    ]
    bases = [min(a for _, a, _ in g) for g in groups]
    weights = [a - b for b, g in zip(bases, groups) for _, a, _ in g]
    scale = gcd(*weights) or 1
    span = 1 + sum(
        c * ((a - b) // scale) for b, g in zip(bases, groups) for _, a, c in g
    )
    if (q // 2 + 1) * (len(v) + 2) * (span + 128) > bit_limit:
        raise ValueError("bitset limit exceeded")
    layers = [bits(g, scale, b, q // 2) for g, b in zip(groups, bases)]
    mass = sum(a * c for _, a, c in groups[1])
    winner = None
    for k in range(q // 2, -1, -1):
        offset = k * sum(bases) - mass
        if winner and -offset - (span - 1) * scale >= winner[0]:
            break
        L, R = layers[0][-1][k], layers[1][-1][k]
        while L:
            l = (L & -L).bit_length() - 1
            L &= L - 1
            for r in closest(R, (-offset // scale) - l):
                cand = abs(offset + (l + r) * scale), k, l, r
                if winner is None or cand < winner:
                    winner = cand
            if winner[0] == 0:
                break
        if winner[0] == 0:
            break
    _, k, l, r = winner
    left, omit = [
        unroll(g, scale, b, p, k, t)
        for g, b, p, t in zip(groups, bases, layers, (l, r), strict=True)
    ]
    return [left[i] if a > 0 else m[i] - omit[i] for i, a in enumerate(v)]


def solve(spec, exhaustive=False):
    _, v, m, q = parse(spec)
    row = pair(v, m)
    slope = abs(sum(b * a for b, a in zip(row, v)))
    step = gcd(*(a - v[0] for a in v))
    rem = q * v[0] % step
    if slope == 0:
        rule = "unit"
    elif not exhaustive and len(m) == 3 and sorted(m) == [1, q - 1, q]:
        rule = "one"
    elif not exhaustive and slope == min(rem, step - rem):
        rule = "residue"
    else:
        row = optimize(v, m, q)
        rule = "unit" if sum(t * a for t, a in zip(row, v)) == 0 else "reachable"
    proof = {"input": spec, "row": row, "rule": rule}
    return proof, verify(spec, proof)


def write_new(path, data):
    """Only install complete new files. A concurrent existing result is never replaced."""
    p = Path(path)
    tmp = None
    try:
        with NamedTemporaryFile(mode="wb", dir=p.parent, delete=False) as f:
            tmp = Path(f.name)
            f.write(data)
        os.link(tmp, p)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def run(inp, out, exhaustive=False, exact=False):
    spec = read(inp)
    if Path(out).exists():
        return verify(spec, read(out), exact)
    proof, report = solve(spec, exhaustive)
    require(not exact or report["exact_choice"], "slope optimal, cost unresolved")
    write_new(out, (json.dumps(proof, separators=(",", ":")) + "\n").encode())
    require(verify(read(inp), read(out), exact) == report, "readback")
    return report


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input")
    p.add_argument("proof")
    p.add_argument(
        "--enumerate", action="store_true", help="bypass the nonunit shortcuts"
    )
    p.add_argument("--exact", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.input, a.proof, a.enumerate, a.exact), indent=2))
