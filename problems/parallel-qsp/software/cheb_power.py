"""Solve the two-bin power family, with a checkpoint after the first assignment."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from itertools import pairwise
from pathlib import Path

from cheb_power_check import (
    check,
    fixed_bin,
    parameters,
    present,
    sample_score,
    samples,
)
from countcuts_check import binary_log
from solve import save
from verify import read, require


def propose(m, bits):
    """Decimal approximations only. The reader proves all root brackets."""
    with localcontext() as ctx:
        ctx.prec = bits // 3 + 32

        def atan(d):
            x, total = Decimal(1) / d, Decimal(0)
            for j in range(2 * ctx.prec):
                nxt = total + x / (2 * j + 1)
                if nxt == total:
                    break
                x /= -(d * d)
                total = nxt
            return total

        unit = (16 * atan(5) - 4 * atan(239)) / (2 * m)
        B = 1 << bits

        def node(j):
            if j == m:
                return 0
            if j > m:
                return -node(2 * m - j)
            x = unit * j
            term = total = Decimal(1)
            for i in range(1, ctx.prec + 1):
                term *= -x * x / ((2 * i - 1) * (2 * i))
                nxt = total + term
                if nxt == total:
                    break
                total = nxt
            return round(B * total)

        return (
            [node(j) for j in range(1, 2 * m, 2)],
            [node(j) for j in range(0, 2 * m + 1, 2)],
        )


def triangle(m):
    front = [(-1) ** j * (2 * j + 1) for j in range(m // 2)]
    return front + [-s for s in reversed(front)]


def even_removal(m):
    return [1 if j % 4 in (0, 3) else -1 for j in range(m)]


def allowed(m, p, limit):
    """Fix the first sign. The last is determined by the sum."""
    stack = [((1,), 1)]
    count = 0
    while stack:
        count += 1
        require(count <= limit, "producer node limit")
        w, total = stack.pop()
        i = len(w)
        if i == m - 1:
            if abs(total) == 1 and abs(w[-1] - total) <= 2:
                v = w + (-total,)
                if v <= tuple(x * v[-1] for x in reversed(v)):
                    yield v
            continue
        bound = min(p, 2 * (m - i) - 1)
        for k in (2, 0, -2):
            t = k - w[-1]
            if abs(t) <= bound and abs(total + t) <= (m - i - 1) * p:
                stack.append((w + (t,), total + t))


def peaks(c, weights, bits):
    """Bisection of the decreasing derivative of the log on each gap."""
    B = 1 << bits
    active = [(x, u << (2 * bits)) for x, u in zip(c, weights) if u]
    out = [B]
    for (x, _), (y, _) in pairwise(active):
        l, r = y + 1, x - 1
        while r > l + 1:
            a = (l + r) // 2
            if sum(u // (a - b) for b, u in active) > 0:
                l = a
            else:
                r = a
        out.append(l)
    return out + [-B]


def evaluate(c, p, w, bits, ticks):
    points = []
    maxima = []
    upper = 0
    for sign in (1, -1):
        weights = [p + sign * t for t in w]
        xs = peaks(c, weights, bits)
        points.append(xs)
        _, price = fixed_bin(c, p, weights, xs, bits, ticks)
        upper += price

        def score(x, weights=weights):
            return sum(
                k * binary_log(abs(x - z) - 1, ticks) for z, k in zip(c, weights) if k
            )

        maxima.append(max(xs, key=score))
    return upper, points, maxima


def start(pair, accuracy):
    m, p = parameters(pair)
    doc = {"format": "pqsp-chebyshev-power-1", "input": pair}
    if p % 2 == 0:
        doc.update(stage="equal", best=[0] * m)
        return doc
    ticks = max(72, accuracy) + (p * m).bit_length()
    bits = ticks + 2 * m.bit_length() + 48
    c, grid = propose(m, bits)
    w = triangle(m) if p >= 36 * m**4 else even_removal(m)
    _, xs, _ = evaluate(c, p, w, bits, ticks)
    doc.update(stage="seed", bits=bits, ticks=ticks, centers=c, peaks=xs, best=w)
    if p < 36 * m**4:
        doc["grid"] = grid
    return doc


def finish(doc, limit):
    m, p = parameters(doc["input"])
    if p >= 36 * m**4:
        require(doc["best"] == triangle(m), "wrong triangle checkpoint")
        doc["stage"] = "triangle"
        return
    require(m <= 30, "use the threshold version above order 30")
    c, bits, ticks = doc["centers"], doc["bits"], doc["ticks"]
    rows = samples(c, doc["grid"], bits, ticks, p)
    results = {}
    incumbent = None
    for word in allowed(m, p, limit):
        lb = sample_score(rows, word)
        if incumbent is not None and lb > incumbent:
            continue
        upper, xs, witnesses = evaluate(c, p, word, bits, ticks)
        results[word] = (upper, xs, witnesses, lb)
        if incumbent is None or upper < incumbent:
            incumbent = upper
    winner = min(results, key=lambda w: results[w][0])
    cutoff, points, _, _ = results[winner]
    cuts = [
        [list(w), *t]
        for w, (_, _, t, lb) in results.items()
        if w != winner and lb < cutoff
    ]
    doc.update(best=list(winner), peaks=points, cuts=cuts, stage="searched")


def run(pair, path, resume=False, pause=False, accuracy=80, limit=5000000):
    output = Path(path)
    if resume:
        doc = read(output)
        result = check(doc, pair, limit, allow_seed=True)
    else:
        require(not output.exists(), "choose a new proof path or resume")
        doc = start(pair, accuracy)
        result = check(doc, pair, limit, allow_seed=True)
        save(doc, output)
    if pause or doc["stage"] != "seed":
        return result
    finish(doc, limit)
    result = check(doc, pair, limit)
    save(doc, output)
    return result


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("input", type=Path)
    a.add_argument("proof", type=Path)
    a.add_argument("--resume", action="store_true")
    a.add_argument("--pause", action="store_true")
    a.add_argument("--accuracy", type=int, default=80)
    a.add_argument("--limit", type=int, default=5000000)
    args = a.parse_args()
    require(args.input.resolve() != args.proof.resolve(), "distinct paths required")
    present(
        run(
            read(args.input),
            args.proof,
            args.resume,
            args.pause,
            args.accuracy,
            args.limit,
        )
    )
