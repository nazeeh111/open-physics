#!/usr/bin/env python3
"""A stand-alone finite check. No solver, root-finder or search-checker imports."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path
import json
import sys

B = 2**128
S = 2**144
SIZE = 352716
FACTOR = Q(3**22, 4**23-3**23)
CLAIM = ("For the specified degree-44 Lorentzian polynomial, the supplied "
         "two-thread split minimizes the cost among 352716 assignments up to "
         "exchange, with normalized squared cost in [1.387268256142,1.387268256153].")


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def disks(poly, coords):
    expected = [Q(0)]*45
    for i in range(23):
        for j in range(i+1):
            expected[2*j] += Q(3**i*(-1)**j*comb(i, j), 4**(i+1))
    need(list(map(Q, poly)) == expected, "polynomial")
    need(expected[0]*FACTOR == expected[-1], "normalization")
    need(len(coords) == 22, "upper root count")
    seen = []
    for x, y in coords:
        need(type(x) is type(y) is int and y > 4, "upper center")
        need(all((x-a)**2+(y-b)**2 > 64 for a, b in seen), "overlap")
        seen.append((x, y))
        # In coordinates (z+u)/B, F(u) = 3(B^2-(z+u)^2).
        # The zeros of F^23-(4 B^2)^23 are the desired ones and F=4 B^2.
        # On |u|<=4 use a second derivative bound for the Taylor tail.
        f = (3*(B*B-x*x+y*y), -6*x*y)
        dz = 6*(abs(x)+y+4)
        need(abs(f[0]-4*B*B)+abs(f[1]) > 8*dz, "extra zero possible")
        bound = isqrt(f[0]**2+f[1]**2)+1+4*dz
        d2 = 23*22*bound**21*dz**2+23*bound**22*6
        q = (1, 0)
        for _ in range(22):
            q = mul(q, f)
        a, b = mul(q, f)
        dx, dy = mul(q, (-138*x, -138*y))
        need(4*max(abs(dx), abs(dy)) > abs(a-(4*B*B)**23)+abs(b)+8*d2,
             "linear term does not dominate")


def positive(row, budget=12000):
    # Every nonnegative argument is covered by t/(2+t) and 1+2t.
    # Clear the denominator in the first child by multiplying by (2+t)^d.
    work = [row]
    d = len(row)-1
    while work:
        budget -= 1
        p = work.pop()
        need(budget >= 0 and p[0] > 0 and p[-1] > 0, "projective bound")
        if min(p) >= 0:
            continue
        work.append([sum(p[i]*comb(d-i, j-i) for i in range(j+1)) << (d-j)
                     for j in range(d+1)])
        work.append([sum(p[i]*comb(i, j) for i in range(j,d+1)) << j
                     for j in range(d+1)])


def cost(group, report, coords):
    lo, hi, point = report
    need(all(type(u) is int for u in report) and 0 < lo <= hi and abs(point) <= B,
         "norm report")
    lower = prod(max(0,abs(point-coords[i][0])-4)**2+(coords[i][1]-4)**2 for i in group)
    scale = B**(2*len(group))
    need(lo*scale <= S*lower, "norm lower endpoint")
    # x=(t-1)/(t+1), t>=0. Coefficients enclose the squared factors
    # after multiplication by (t+1)^2, with a uniform additive allowance.
    row = [1]
    for i in group:
        a, b = coords[i]
        err = 8*(B+abs(a)+b)+32
        c = [(B+a)**2+b*b+err, 2*(a*a-B*B+b*b+err), (B-a)**2+b*b+err]
        new = [0]*(len(row)+2)
        for j, q in enumerate(row):
            for k, val in enumerate(c):
                new[j+k] += q*val
        row = new
    positive([hi*scale*comb(len(row)-1,j)-S*u for j,u in enumerate(row)])
    return Q(lo,S), Q(hi,S)


def sweep(coords, points, bins, threshold):
    need(len(points) == 9 and all(len(p) == 2 and
         all(type(t) is int and abs(t) <= B for t in p) for p in points), "probe pairs")
    def weights(t):
        return [((max(abs(t-x)-4, 0)**2+(y-4)**2) << 64)//(B*B) for x,y in coords]
    marks = [(weights(x), weights(y)) for x,y in points]
    # No sorting, no tolerance pruning and no use of a presumed symmetry
    # other than exchanging the two bins.
    cut_count = [0]*len(points)
    target = -(-(threshold.numerator << (22*64))//threshold.denominator)
    win = next(tuple(sorted(g)) for g in bins if 0 in g)
    for tail in combinations(range(1,22), 10):
        a = (0,)+tail
        if a == win:
            continue
        b = tuple(i for i in range(1,22) if i not in tail)
        for j, (u,v) in enumerate(marks):
            if prod(u[i] for i in a)*prod(v[i] for i in b) >= target:
                cut_count[j] += 1
                break
        else:
            raise ValueError("uncovered competitor")
    need(sum(cut_count)+1 == SIZE == comb(22,11)//2, "incomplete count")
    return cut_count


def inspect(proof):
    obj = json.loads(Path(proof).read_bytes())
    core = obj["core"]
    layer, = core["roots"]["layers"]
    centers = layer["centers"]
    disks(core["polynomial"], centers)
    best = core["job"]["best"]
    bins = best["bins"]
    need(len(bins) == 2 and len(bins[0]) == 11 and
         all(type(i) is int for g in bins for i in g)
         and sorted(bins[0]+bins[1]) == list(range(22)), "invalid split")
    a, b = (cost(g, best["norms"][j], centers) for j,g in enumerate(bins))
    lo, hi = a[0]*b[0]*FACTOR, a[1]*b[1]*FACTOR
    need(Q("1.387268256142") <= lo <= hi <= Q("1.387268256153"), "cost enclosure")
    counts = sweep(centers, obj["points"], bins, a[1]*b[1])
    return counts


def verify(request):
    need(request["objective"] == Path("objective.md").read_text(), "objective mismatch")
    answer = request["response"]
    need(answer["claim"] == CLAIM, "claim changed")
    need(answer["certificate"]["partitions"] == SIZE, "partition count changed")
    counts = inspect("proof.json")
    need(answer["certificate"]["counts"] == counts, "cut counts changed")
    return {"status":"verified", "verified_claim":CLAIM,
            "detail":"Checked 44 roots, both factor norms and the nine sample inequalities "
                     "by enumeration of every competing assignment."}


if __name__ == "__main__":
    try:
        print(json.dumps(verify(json.load(sys.stdin))))
    except Exception as e:
        print(json.dumps({"status":"unresolved", "detail":str(e)}))
