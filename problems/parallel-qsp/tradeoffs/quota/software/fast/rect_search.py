"""Branch and bound on full-product intervals and pairs of quota probes.

--steps counts additional interval or square bisections (one square creates
four children). Incomplete records remain independently verifiable.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from heapq import heappop, heappush
from os import link, replace
from pathlib import Path
from tempfile import NamedTemporaryFile

from rect_check import (
    FORMAT,
    analyze,
    encode,
    fingerprint,
    leaves,
    point,
    read,
    summary,
    verify,
    witness,
)
from rect_math import Domain, halves, integer, need, prefix, quarters


def tree(queue, arity):
    active = {code for _hi, code, _box in queue}
    parts = []
    stack = [1]
    while stack:
        code = stack.pop()
        if code in active:
            parts.append(".")
        else:
            parts.append("+")
            stack.extend(arity * code + j for j in range(arity - 1, -1, -1))
    return "".join(parts)


def solve(doc, bits=14, steps=2000, previous=None):
    D = Domain(doc)
    integer(bits, 1, 128)
    need(type(steps) is int and steps >= 0, "invalid step budget")
    if previous is None:
        line = plane = "."
        probe = None
        at = F(0)
        while not D.zero_free(at):
            at = at / 2 if at else F(1, 2)
    else:
        prior = verify(doc, previous)
        need(bits == prior["bits"], "different target precision")
        if prior["complete"]:
            return previous
        line = previous["line"]
        plane = previous["plane"]
        probe = previous["probe"]
        at = point(previous["peak"])
    lo = D.point(at)
    intervals = []

    def visit(code, cell, cap):
        nonlocal lo, at
        a, b, d = cell
        for t in (F(a, d), F(a + b, 2 * d), F(b, d)):
            price = D.point(t)
            if price > lo:
                lo, at = price, t
        heappush(intervals, (-cap, code, cell))

    for code, cell, cap in leaves(line, True, D.whole):
        visit(code, cell, cap)
    while steps and -intervals[0][0] > lo * (1 + F(1, 1 << (bits + 4))):
        minus, code, cell = heappop(intervals)
        for j, sub in enumerate(halves(cell)):
            visit(2 * code + j, sub, min(-minus, D.whole(sub)))
        steps -= 1
    hi = -intervals[0][0]
    attained = witness(D, probe)

    def safe(x):
        step = F(-1 if x > 0 else 1, 1 << (bits + 8))
        while not D.zero_free(x):
            x += step
            step /= 2
        return x

    tested = set()

    def test(x, y):
        nonlocal attained, probe
        if x == y or (x, y) in tested:
            return
        tested.add((x, y))
        x, y = safe(x), safe(y)
        a = D.values(x.numerator, x.denominator)
        b = D.values(y.numerator, y.denominator)
        den = x.denominator ** (2 * D.m) * y.denominator ** (2 * (D.n - D.m))
        price, j, order = max(D.candidates(a, b))
        if price <= max(lo, attained) * den:
            return
        g = prefix(order, D.counts, j)
        if g is not None:
            raw = [str(x), str(y), g]
            actual = witness(D, raw)
            if actual > max(lo, attained):
                attained, probe = actual, raw

    grid = sorted({at, F(-1), F(-1, 2), F(0), F(1, 2), F(1)})
    for x in grid:
        for y in grid:
            test(x, y)
    boxes = []

    def upper_bound(box):
        return D.upper(box, lo)

    def consider(code, box, upper):
        a, b, c, e, d = box
        if upper > max(lo, attained):
            test(F(a + b, 2 * d), F(c + e, 2 * d))
        heappush(boxes, (-upper, code, box))

    for code, box, upper in leaves(plane, False, upper_bound):
        consider(code, box, upper)
    while steps:
        ceiling = -boxes[0][0]
        if analyze(lo, hi, attained, ceiling, bits)["complete"]:
            break
        if ceiling <= attained and attained > hi:
            break
        if boxes[0][2][-1].bit_length() > 2 * bits + 80:
            break
        minus, code, box = heappop(boxes)
        for j, child in enumerate(quarters(box)):
            consider(4 * code + j, child, min(-minus, upper_bound(child)))
        steps -= 1
    return {
        "format": FORMAT,
        "input": fingerprint(doc),
        "bits": bits,
        "peak": str(at),
        "probe": probe,
        "line": tree(intervals, 2),
        "plane": tree(boxes, 4),
    }


def run(path, out, bits, steps, resume):
    need(path.resolve() != out.resolve(), "choose different paths")
    doc = read(path)
    original = None
    previous = None
    if resume:
        need(out.is_file() and not out.is_symlink(), "invalid checkpoint")
        original = out.read_bytes()
        previous = read(out)
    else:
        need(not out.exists(), "existing result, use --resume")
    proof = solve(doc, bits, steps, previous)
    report = verify(doc, proof)
    if proof == previous:
        return report
    if previous is not None:
        old = verify(doc, previous)
        need(
            old["lower"] <= report["lower"] <= report["upper"] <= old["upper"],
            "checkpoint would lose an enclosure",
        )
    blob = (encode(proof) + "\n").encode()
    with NamedTemporaryFile(dir=out.parent, delete=False) as f:
        tmp = Path(f.name)
        f.write(blob)
    try:
        need(read(tmp) == proof and read(path) == doc, "input or output changed")
        if original is None:
            link(tmp, out)
        else:
            need(out.read_bytes() == original and not out.is_symlink(), "checkpoint changed")
            replace(tmp, out)
        need(out.read_bytes() == blob, "readback failed")
    finally:
        tmp.unlink(missing_ok=True)
    return report


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--bits", type=int, default=14)
    p.add_argument("--steps", type=int, default=2000)
    p.add_argument("--resume", action="store_true")
    a = p.parse_args()
    print(encode(summary(run(a.input, a.output, a.bits, a.steps, a.resume))))
