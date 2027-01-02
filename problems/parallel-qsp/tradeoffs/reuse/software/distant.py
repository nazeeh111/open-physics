"""Certified bounds on the worst log ratio of a given packet assignment.

The roots must all have modulus larger than two in the original coordinate.
The bounds use rational arithmetic and require no optimizer for the norms.
"""
import json
import sys
from fractions import Fraction as Q
from packets import allocate, rational, scores, validate
from threshold import log_interval


def maximum_log_bounds(roots, groups):
    """Return a dict from p to rational (lower,upper) for max log K(S)."""
    n, d = len(roots), len(groups)
    if n == 0 or d < 2:
        raise ValueError("Need at least two nonempty packets.")
    validate(groups, d, n)
    roots = [(rational(a), rational(b)) for a, b in roots]
    if any(a*a+b*b <= 4 for a, b in roots):
        raise ValueError("Every root must have modulus above two.")
    data = scores(roots)
    err = 4*sum(h for w, h in data)
    vals = sorted(sum(data[i][0] for i in g) for g in groups)
    total = sum(vals)
    low = high = Q(0)
    out = {}
    for p in range(1, d//2+1):
        low += vals[p-1]
        high += vals[-p]
        peak = max(abs(s)+abs(total-s)-abs(total) for s in (low, high))
        out[p] = max(Q(0), peak-err), peak+err
    return out


def show(x, up=False):
    val = -((-10**8*x)//1) if up else (10**8*x)//1
    a, b = divmod(val, 10**8)
    return f"{a}.{b:08d}"


def control():
    d, q, n, B, C = 8, 16, 128, 255, 32511
    data = [(B, 0)]+[(-C, 0)]*(n-1)
    _, groups = allocate(data, d)
    bound = maximum_log_bounds(data, groups)
    # M(t) = max (B-x)(C+x)^t. Its critical point before clipping
    # to [-1,1] is (tB-C)/(t+1), increasing in t.
    x0 = Q((n-1)*B-C, n)
    if not (-1 < x0 < 1 and Q((n-q-1)*B-C, n-q) < -1):
        raise ArithmeticError("Unexpected maximum")
    shift = log_interval(Q(B+1)/(B-x0))
    minus = log_interval(Q(C-1)/(C+x0))
    plus = log_interval(Q(C+1)/(C+x0))
    print("128 roots, eight packets, all subsets checked by slope extremes.")
    print("p  lower bound  true log interval         upper bound")
    for p, (a,b) in bound.items():
        # A marker-containing side of size k maximizes at x=-1.
        # The other side maximizes at x=1. The ratio is largest at k=pq.
        k = p*q
        lo, hi = [shift[j]+(k-1)*minus[j]+(n-k)*plus[j] for j in (0,1)]
        if not a <= lo <= hi <= b:
            raise ArithmeticError("Log interval missed", p)
        print(p, show(a), "["+show(lo)+", "+show(hi, True)+"]", show(b, True))


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        data = json.load(sys.stdin)
        table = maximum_log_bounds(data["roots"], data["packets"])
        print(json.dumps({p: [str(a), str(b)] for p, (a,b) in table.items()}))
    elif sys.argv[1:]:
        raise SystemExit("Usage: distant.py [--stdin]")
    else:
        control()
