#!/usr/bin/env python3
"""An exact sufficient test for the height and local count conditions.

Use quoted rational coordinates, nonnegative heights and positive integer
multiplicities. The number of bands controls the final depth summary.
No asymptotic conclusion can be checked on just one finite input.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as F
import json
import re
from pathlib import Path
import sys


def require(flag, text):
    if not flag:
        raise ValueError(text)


def rational(token):
    require(type(token) in (str, int), "Use an integer or a quoted rational")
    if type(token) is str:
        require(re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", token), "Invalid rational")
    return F(token)


def rows(values, elevated):
    require(type(values) is list, "Expected a list of rows")
    for row in values:
        require(type(row) is list and len(row) == 3, "A row contains t, b and count")
        x, h = (rational(v) for v in row[:2])
        require(type(row[2]) is int and row[2] > 0, "Expected a positive integer count")
        require(h > 0 if elevated else h >= 0, "Invalid height in this list")
        yield x, h, row[2]


def height_failure(primary, all_sites, kappa, D):
    """Compute the lower envelope of D*b + kappa*|x-t| by two sweeps."""
    order = sorted(range(len(all_sites)), key=lambda i: all_sites[i][0])
    best = [None]*len(all_sites)
    for direction in (1, -1):
        prior = None
        for i in order[::direction]:
            t, b, _ = all_sites[i]
            shift = direction*kappa*t
            prior = D*b-shift if prior is None else min(prior,D*b-shift)
            proposal = prior+shift
            best[i] = proposal if best[i] is None else min(best[i],proposal)
    for i, (_, b, _) in enumerate(primary):
        if b > best[i]:
            return {"primary_row":i, "height":str(b), "allowed":str(best[i])}
    return None


def dyadic(b):
    """Largest binary power less than or equal to positive b."""
    p = b.numerator.bit_length()-b.denominator.bit_length()
    h = F(2)**p
    return h if h <= b else h/2


def counts(queries, sites, closed):
    """For [x,x+h) count sites of height <= h, or < 2h in the open version."""
    order = sorted(sites, key=lambda row: row[1])
    pts = sorted({x for x,_,_ in sites})
    tree = [0]*(len(pts)+1)

    def add(x, n):
        j = bisect_left(pts,x)+1
        while j < len(tree):
            tree[j] += n
            j += j & (-j)

    def prefix(x):
        j = bisect_left(pts,x)
        n = 0
        while j:
            n += tree[j]
            j -= j & (-j)
        return n

    pos = 0
    for h, x in queries:
        while pos < len(order):
            y, b, n = order[pos]
            if not (b <= h if closed else b < 2*h):
                break
            add(y,n)
            pos += 1
        yield prefix(x+h)-prefix(x)


def box_failure(primary, displaced, demand):
    boxes = set()
    for t,b,_ in displaced:
        h = dyadic(b)
        boxes.add((h,h*(t//h)))
    boxes = sorted(boxes)
    available = counts(boxes,primary,True)
    required = counts(boxes,displaced,False)
    for (h,x),a,b in zip(boxes,available,required):
        if a < demand*b:
            return len(boxes), {"left":str(x), "width":str(h),
                                "available":a,"required":demand*b}
    return len(boxes),None


def cover(heights, limit):
    """Minimize the sum of log widths for at most limit positive height bands."""
    heights = sorted(set(heights))
    if not heights:
        return []
    gaps = sorted(range(1,len(heights)),key=lambda j: -heights[j]/heights[j-1])
    indices = [0] + sorted(gaps[:limit-1]) + [len(heights)]
    return [[str(heights[i]),str(heights[j-1])] for i,j in zip(indices,indices[1:])]


def solve(data):
    require(type(data) is dict and set(data)=={"kappa","D","primary","displaced","bands"},
            "Expected kappa, D, primary, displaced and bands")
    kappa, D = rational(data["kappa"]), rational(data["D"])
    require(0 <= kappa < 1 and D >= 1, "Expected 0 <= kappa < 1 and D >= 1")
    limit = data["bands"]
    require(type(limit) is int and limit >= 1, "bands must be a positive integer")
    primary = list(rows(data["primary"],False))
    displaced = list(rows(data["displaced"],True))
    both = primary+displaced
    n = sum(m for _,_,m in both)
    require(n >= 2, "The polynomial needs degree at least two")
    k = (1+kappa)/2
    delta = (1-k*k)/(3072*(1+k*k)**2)
    demand = -(F(-3)//delta)
    fail = height_failure(primary,both,kappa,D)
    boxes, missing = box_failure(primary,displaced,demand)
    heights = [b for t,b,_ in displaced if t*t+b*b <= 16 and F(1,n**3)<b<F(1,8)]
    return {
        "n": n, "delta": str(delta), "demand_per_occurrence": demand,
        "dyadic_boxes": boxes, "height_failure": fail, "box_failure": missing,
        "passes_sufficient_test": fail is None and missing is None,
        "height_bands": cover(heights,limit),
    }


def unique(pairs):
    output = {}
    for key,value in pairs:
        require(key not in output, "Duplicate input key")
        output[key] = value
    return output


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    args = parser.parse_args()
    try:
        item = json.loads(args.file.read_text(encoding="utf-8"),object_pairs_hook=unique)
        print(json.dumps(solve(item),sort_keys=True,indent=2))
    except (ValueError,ZeroDivisionError,OverflowError,OSError,RecursionError) as exc:
        print("Invalid input.",exc,file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
