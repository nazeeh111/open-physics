"""Choose polynomial divisors with prescribed degrees and a label budget."""

import json
from argparse import ArgumentParser
from itertools import combinations

from extrema import enclosure, load, natural, require, save
from shift_check import (
    cost,
    enumerate_floor,
    grid,
    grid_values,
    instance,
    packing,
    verify,
)


def words(n, h, b):
    for p in range(h, b + 1):
        for plus in combinations(range(n), p):
            free = [i for i in range(n) if i not in plus]
            for minus in combinations(free, p - h):
                yield tuple(int(i in plus) - int(i in minus) for i in range(n))


def improve(z, h, b, data, steps):
    # Exact grid arithmetic only ranks proposals. The continuous checker
    # treats the winning word the same as any externally provided choice.
    n = len(z)
    origin = sorted(range(n), key=lambda j: min(row[j] for row in data), reverse=True)[:h]
    s = tuple(int(i in origin) for i in range(n))
    for _ in range(steps):
        current = grid_values(data, s)
        best = max(current) / min(current)
        next_word = s
        # Move a unit from one index to another. Includes adding or
        # cancelling a pair and relocating a charge of either sign.
        for i in range(n):
            if s[i] < 0:
                continue
            for j in range(n):
                if i == j or s[j] > 0:
                    continue
                trial = list(s)
                trial[i] -= 1
                trial[j] += 1
                if trial.count(1) > b:
                    continue
                vals = [v * row[j] / row[i] for v, row in zip(current, data)]
                score = max(vals) / min(vals)
                if score < best:
                    best, next_word = score, tuple(trial)
        if next_word == s:
            break
        s = next_word
    return s


def solve(inp, full=False, bits=36, steps=12):
    z, h, b, d = instance(inp)
    n = len(z)
    require(not full or n <= 9, "full enumeration supports at most nine sites")
    require(natural(bits, 1) <= 256, "bits")
    data = grid(z)
    seed = improve(z, h, b, data, natural(steps))
    depth = bits + 12 + n.bit_length()
    while depth <= 1024:
        best = seed
        lo, hi = cost(z, best, depth)
        if full:
            for s in words(n, h, b):
                v = grid_values(data, s)
                if max(v) >= hi * min(v):
                    continue
                l, t = cost(z, s, depth)
                if t < hi:
                    lo, hi, best = l, t, s
        price = enclosure((lo, hi), bits)
        if (price[1] - price[0]) * (1 << bits) > 4 * price[0]:
            depth *= 2
            continue
        add = [i for i, c in enumerate(best) if c == 1]
        drop = [i for i, c in enumerate(best) if c == -1]
        common = [i for i, c in enumerate(best) if c == 0][: d + h - len(add)]
        proof = dict(
            format="change-1",
            input=inp,
            bits=bits,
            depth=depth,
            upper=sorted(add + common),
            lower=sorted(drop + common),
            range_squared=price,
            packing_squared=str(packing(z)),
        )
        if full:
            runner, count, checks = enumerate_floor(z, h, b, best, hi, depth)
            floor = lo if runner is None else min(lo, runner)
            opt = enclosure((floor, hi), bits)
            if (opt[1] - opt[0]) * (1 << bits) > 8 * opt[0]:
                depth *= 2
                continue
            proof["global"] = dict(
                optimum=opt,
                words=count,
                refined=checks,
                separated=(runner is None or runner >= hi),
            )
        verify(inp, proof, full)
        return proof
    raise ArithmeticError("increase subdivision limit")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("certificate")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--steps", type=int, default=12)
    ap.add_argument("--bits", type=int, default=36)
    a = ap.parse_args()
    inp = load(a.input)
    result = solve(inp, a.search, a.bits, a.steps)
    save(a.certificate, result)
    print(json.dumps(verify(inp, load(a.certificate), a.search), indent=2))
