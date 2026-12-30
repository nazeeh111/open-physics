"""Find the worst multiplicities of a bounded-degree pair of roots.

The optional decimal Newton step supplies only candidate endpoints.
Every sign, every comparison and the final certificate use integer bounds.
"""
from decimal import Decimal, localcontext
import json
from pathlib import Path
import sys

from envelope_read import (compare, cost_interval, directed_sign, need, neighborhood,
                           parser, problem, verify)


def propose(n, m, p):
    with localcontext() as ctx:
        # 0.31 > log10(2). The extra digits allow for the small minority.
        ctx.prec = 32 + (31 * (p + n.bit_length()) + 99) // 100
        x = Decimal(m) / n
        y = 1 - x
        c = x * x.ln() + y * y.ln()
        level = (Decimal("7.18") / x).ln()
        for _ in range(6 + p.bit_length()):
            e, u, v = (-level).exp(), (-x * level).exp(), (-y * level).exp()
            value = (x * y * level + c + (1-e).ln() - x * (1+u).ln() - y * (1+v).ln())
            derivative = x * y + e / (1-e) + x * x * u / (1+u) + y * y * v / (1+v)
            nxt = level - value / derivative
            if nxt == level:
                break
            level = nxt
        return int((-level / n).exp() * (1 << p))


def bracket(n, m, p, w, bisection):
    def test(a, up):
        return directed_sign(m, n-m, a, p, w, up)

    if not bisection:
        try:
            center = propose(n, m, p)
            lo, hi = center-1, center+2
            if 0 < lo < hi < (1 << p) and test(lo, True) < 0 < test(hi, False):
                return [lo, hi]
        except (ArithmeticError, ValueError):
            pass
    lo, hi = 0, 1 << p
    while hi-lo > 1:
        mid = (lo + hi) // 2
        if test(mid, True) < 0:
            lo = mid
        elif test(mid, False) > 0:
            hi = mid
        else:
            # The sign interval contains zero. Move outward by two grid units.
            lo, hi = mid-2, mid+2
            break
    need(0 < lo < hi < (1 << p) and test(lo, True) < 0 < test(hi, False),
         "failed to enclose tuning root")
    return [lo, hi]


def generate(n, k, q, bits=48, bisection=False):
    b, p, w = problem(n, k, q, bits)
    saved, costs = {}, {}

    def value(m):
        if m not in saved:
            saved[m] = bracket(n, m, p, w, bisection)
            costs[m] = cost_interval(n, q, m, saved[m], p, w)
        return costs[m]

    j, l = 1, b
    while j < l:
        m = (j + l) // 2
        a, c = value(m), value(m+1)
        if compare(a[1], c[0]) < 0:
            j = m+1
        elif compare(a[0], c[1]) > 0:
            l = m
        else:
            # Neither neighbor is certified better. The curvature bound
            # separates these two from all other candidates.
            j, l = m, m+1
            break
    rows = neighborhood(b, j, l)
    for m in rows:
        value(m)
    proof = dict(request=[n, k, q, bits], first=j, last=l,
                 brackets=[saved[m] for m in rows])
    verify(n, k, q, bits, proof)
    return proof


def main():
    p = parser(__doc__)
    p.add_argument("destination", help="new file for the certificate")
    p.add_argument("--bisection", action="store_true", help="use integer operations only")
    args = p.parse_args()
    proof = generate(args.n, args.k, args.q, args.bits, args.bisection)
    result = verify(args.n, args.k, args.q, args.bits, proof)
    with Path(args.destination).open("x", encoding="utf-8") as file:
        file.write(json.dumps(proof, sort_keys=True, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as error:
        sys.exit(str(error))
