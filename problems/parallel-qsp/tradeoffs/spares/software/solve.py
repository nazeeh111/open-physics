"""Find certified bounds for the signed cost of an even response.

Exact simplex pivots on the dual mass problem and Bernstein subdivision.
Each returned upper bound has a continuum certificate. Each accepted
record is verified before writing.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from heapq import heappush, heappop
from math import comb, lcm
from pathlib import Path
import json

from threshold import tolerance
from verify import VERSION, coefficients, display, need, request, verify


def chebyshev(k, s):
    # Twice the target minus one is T_k(2y-1).
    a, b = [1], [-1, 2]
    for _ in range(1, k):
        t = [0] * (len(b) + 1)
        for j, v in enumerate(b):
            t[j] -= 2 * v
            t[j + 1] += 4 * v
        for j, v in enumerate(a):
            t[j] -= v
        a, b = b, t
    b[0] += 1
    return [v // 2 for v in b] + [0] * s


def bernstein(coeff):
    m = len(coeff) - 1
    den = lcm(*(comb(m, j) for j in range(m + 1)))
    scaled = [c * (den // comb(m, j)) for j, c in enumerate(coeff)]
    return tuple(sum(comb(i, j) * scaled[j] for j in range(i + 1))
                 for i in range(m + 1)), den


def halve(row):
    m = len(row) - 1
    left, right = [], []
    for j in range(m, -1, -1):
        left.append(row[0] << j)
        right.append(row[-1] << j)
        row = tuple(row[i] + row[i + 1] for i in range(j))
    return tuple(left), tuple(reversed(right))


def locate(residual, scale, unit, d0):
    """Return an approximate maximizer plus a rigorous absolute upper bound."""
    row, d = bernstein(residual)
    m = len(row) - 1
    d *= scale

    def piece(r, i, h):
        return -Q(max(map(abs, r)), d << (m * h)), h, i, r

    heap = [piece(row, 0, 0)]
    best, sign, point = Q(-1), 1, Q(0)
    for _ in range(20000):
        neg, h, i, r = heappop(heap)
        for j, x in enumerate([r[0], r[-1]]):
            y = Q(abs(x), d << (m * h))
            if y > best:
                best, sign, point = y, (1 if x >= 0 else -1), Q(i + j, 1 << h)
        # Coarse dyadic points suffice until the remaining violation is tiny.
        if best + max(unit, (best - d0) / 16) >= -neg:
            return point, sign, -neg, best
        need(h < 106, "increase search depth")
        for j, half in enumerate(halve(r)):
            heappush(heap, piece(half, 2 * i + j, h + 1))
    raise ValueError("increase search budget")


def column(tag, coeff, d):
    m = len(coeff) - 1
    if type(tag) is int:
        return [int(i == tag) for i in range(2 * m + 2)], 0
    y, sign = tag
    powers = [y.numerator**j * y.denominator**(m - j) for j in range(m + 1)]
    z = sum(c * p for c, p in zip(coeff, powers))
    return [t for p in powers for t in (sign * p, -sign * p)], (
        sign * d.denominator * z - d.numerator * powers[0]
    )


class Table:
    """Integer inverse numerator V, denominator D and basis costs C."""

    def __init__(self, coeff, d):
        self.q, self.d = coeff, d
        self.n = 2 * len(coeff)
        self.names = list(range(self.n))
        self.C = [0] * self.n
        self.V = [[int(i == j) for j in self.names] for i in self.names]
        self.D = 1

    def swap(self, entering):
        w, c = column(entering, self.q, self.d)
        direction = [sum(x * y for x, y in zip(row, w)) for row in self.V]
        _, r = min((Q(sum(row), t), i)
                   for i, (row, t) in enumerate(zip(self.V, direction)) if t > 0)
        pivot = direction[r]
        for i in range(self.n):
            if i == r:
                continue
            nxt = []
            for x, y in zip(self.V[i], self.V[r]):
                a, b = divmod(pivot * x - direction[i] * y, self.D)
                need(not b, "nonintegral pivot")
                nxt.append(a)
            need(sum(nxt) >= 0, "lost feasibility")
            self.V[i] = nxt
        self.D = pivot
        self.C[r] = c
        self.names[r] = entering

    def prices(self):
        return [sum(c * z for c, z in zip(self.C, col)) for col in zip(*self.V)]

    def record(self, prices, bound):
        costs = {}
        for tag, row in zip(self.names, self.V):
            if type(tag) is int:
                continue
            y, sign = tag
            weight = Q(sum(row) * sign * y.denominator**(len(self.q) - 1), self.D)
            costs[y] = costs.get(y, Q(0)) + weight
        t = min(Q(1), self.d / bound) if bound else Q(1)
        c = [Q(x) + t * (v - x) for x, v in zip(self.q, prices)]
        return [str(v) for v in c], [[str(y), str(v)] for y, v in sorted(costs.items()) if v]


def solve(k, s, delta, bits=18, max_steps=600, other=None):
    need(type(k) is int and 1 <= k <= 32 and type(s) is int and 0 <= s <= 16,
         "degree range")
    need(type(bits) is int and 1 <= bits <= 38, "use 1 to 38 bits")
    need(type(max_steps) is int and 1 <= max_steps <= 10000, "iteration limit")
    d = tolerance(delta)
    coeff = chebyshev(k, s) if other is None else request(other, k) + [0] * s
    doc = dict(version=VERSION, k=k, s=s, error=str(d))
    gap = Q(1, 1 << bits)
    if other is None and d >= Q(1, 2):
        doc.update(coefficients=[str(1 - d)] + ["0"] * (k + s), dual=[])
        return doc, verify(doc, k, s, d, gap), 0
    # Clear denominators in the target and tolerance together.
    multiple = lcm(*(v.denominator for v in coeff))
    original = d
    coeff = [int(v * multiple) for v in coeff]
    d *= multiple
    table = Table(coeff, d)
    seen = set()
    for steps in range(max_steps):
        basis = tuple(table.names)
        need(basis not in seen, "degenerate cycle")
        seen.add(basis)
        y = table.prices()
        if min(y) < 0:
            table.swap(y.index(min(y)))
            continue
        scale = table.D * d.denominator
        price = [y[i] - y[i + 1] for i in range(0, table.n, 2)]
        residual = [scale * c - z for c, z in zip(coeff, price)]
        lb = Q(sum(y), scale)
        if d:
            unit = gap * d * (lb or 1) / (8 * sum(map(abs, coeff)))
        else:
            unit = Q(1, 1 << 32)
        pt, sign, bound, best = locate(residual, scale, unit, d)
        # Mix a little of the known target to repair the last violation.
        if not bound or (d and ((lb and bound <= d + 2 * unit) or bound <= d)):
            # The same Bernstein cover works after shrinking by d/bound.
            c, z = table.record([Q(p, scale) for p in price], bound)
            doc.update(coefficients=[str(Q(x) / multiple) for x in c], dual=z)
            return doc, verify(doc, k, s, original, gap, other), steps
        if not d and not best:
            # A nonzero degree-m residual cannot vanish on all m+1 nodes.
            m = k + s
            for i in range(m + 1):
                w = sum(x * i**j * m**(m-j) for j, x in enumerate(residual))
                if w:
                    pt, sign, best = Q(i, m), (1 if w > 0 else -1), Q(abs(w), scale*m**m)
                    break
        need(best > d, "no violating point found")
        table.swap((pt, sign))
    raise ValueError("iteration limit reached")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--k", required=True, type=int)
    p.add_argument("--spares", required=True, type=int)
    p.add_argument("--error", required=True)
    p.add_argument("--bits", type=int, default=18)
    p.add_argument("--steps", type=int, default=600)
    p.add_argument("--target", help="file containing coefficients in x squared")
    opt = p.parse_args()
    record, (lo, hi, leaves), steps = solve(
        opt.k, opt.spares, opt.error, opt.bits, opt.steps, coefficients(opt.target, opt.k)
    )
    need(len(json.dumps(record, indent=2)) < 1000000, "record size")
    with opt.output.open("x", encoding="ascii") as stream:
        json.dump(record, stream, indent=2)
        stream.write("\n")
    print("Optimal weight between", display(lo), "and", display(hi, up=True))
    print("Pivots", steps, "subintervals", leaves)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as exc:
        raise SystemExit(str(exc)) from exc
