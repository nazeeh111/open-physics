"""Two bins of q odd factors, with one plus and one minus per slope.

Exact rational unit-cost decision. For other inputs enclose the optimum
and return a near minimizer, reporting ambiguity instead of guessing ties.
The amplitude interval encloses K. The squared interval encloses K^2.
The exact comparison by resultants in the paper is not required here.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, prod
from pathlib import Path

from check import insist, load, rational
from poly import save


def spread(slopes):
    q = len(slopes)
    insist(q >= 3 and q%2 == 1 and all(0<c<1 for c in slopes), "paired slope domain")
    delta = max(slopes)-min(slopes)
    return max(0,q//2-ceil(min(slopes)/delta)) if delta else 0


def load_sum(indices, slopes):
    q = len(slopes)
    return sum(slopes[i] if i<q else -slopes[i-q] for i in indices)


def candidates(slopes):
    """The first q labels have plus signs. Orient by a strict plus majority."""
    s = spread(slopes)
    q = len(slopes)
    m = q//2
    order = sorted(range(q),key=slopes.__getitem__)
    low = order[:m+1]
    high = order[m+1:]
    sorted_choice = tuple(sorted(low+[q+i for i in high]))
    yield sorted_choice
    if load_sum(sorted_choice,slopes)>=0:
        return
    # Include both order extremes for each admissible count of plus signs.
    for p in range(m+1,q+1):
        for seq in (order,order[::-1]):
            choice = tuple(sorted(seq[:p]+[q+i for i in seq[p:]]))
            if choice!=sorted_choice:
                yield choice
    delta = max(slopes)-min(slopes)
    threshold = max(slopes)+min(slopes)
    baseline = [1 if 2*c<threshold else 2 for c in slopes]
    # 0 neither, 1 plus, 2 minus, 3 both.
    for size in range(min(q,2*s+3)+1):
        for change in combinations(range(q),size):
            options = [[v for v in range(4) if v!=baseline[i]] for i in change]
            for vector in product(*options):
                raw = baseline.copy()
                for i,t in zip(change,vector):
                    raw[i] = t
                if raw.count(0)!=raw.count(3) or raw.count(1)<=raw.count(2):
                    continue
                row = tuple([i for i,t in enumerate(raw) if t&1]+
                            [q+i for i,t in enumerate(raw) if t&2])
                if abs(load_sum(row,slopes))<=delta:
                    yield row


def peak(row, slopes, bits):
    q = len(slopes)
    coeff = [slopes[i] if i<q else -slopes[i-q] for i in row]
    def value(t):
        return prod(1+t*v for v in coeff)
    def derivative(t):
        # Log derivative. The function is positive on [-1,1].
        return sum(v/(1+t*v) for v in coeff)
    lo,hi = Q(-1),Q(1)
    if derivative(lo)<=0:
        return value(lo),value(lo)
    if derivative(hi)>=0:
        return value(hi),value(hi)
    # On the final interval bound each factor separately by its larger value.
    # Product ratio <= exp(2^-bits/16) by the minimum distance to zero.
    steps = bits+6+ceil(Q(q)/(1-max(slopes))).bit_length()
    for _ in range(steps):
        mid = (lo+hi)/2
        if derivative(mid)>0:
            lo = mid
        else:
            hi = mid
    return max(value(lo),value(hi)),prod(1+v*(hi if v>0 else lo) for v in coeff)


def solve(slopes,bits=28,decision=False):
    insist(type(slopes) in (tuple,list), "expected slope array")
    slopes = list(map(rational,slopes))
    s = spread(slopes)
    q = len(slopes)
    insist(type(bits) is int and 1<=bits<=1024,"bits outside 1..1024")
    eligible = 0
    winner = upper = lower = rival = None
    for row in candidates(slopes):
        eligible+=1
        if load_sum(row,slopes)==0:
            return dict(unit=True,bin=row,parameter=s,inspected=eligible,
                        amplitude=["1","1"],squared=["1","1"],certified=True)
        if decision:
            continue
        other = sorted(set(range(2*q))-set(row))
        a,b = peak(row,slopes,bits)
        c,d = peak(other,slopes,bits)
        l,h = max(Q(1),a*c),b*d
        if lower is None or l<lower:
            lower = l
        if upper is None or h<upper:
            if upper is not None:
                rival = winner_low if rival is None else min(rival,winner_low)
            winner,upper,winner_low = row,h,l
        elif row!=winner:
            rival = l if rival is None else min(rival,l)
    if decision:
        return dict(unit=False,parameter=s,inspected=eligible)
    # A product of long rationals can exceed Python's default decimal
    # conversion limit. Round out on a short dyadic grid only for output.
    scale = 1 << (bits+6)
    lo = Q((scale*lower)//1,scale)
    hi = Q(ceil(scale*upper),scale)
    insist(1<=lo<=lower<=upper<=hi and hi**2<=lo**2*(1+Q(1,1<<bits)),
           "optimizer precision")
    return dict(unit=False,parameter=s,inspected=eligible,bin=winner,
                amplitude=[lo,hi],squared=[lo**2,hi**2],
                certified=rival is None or upper<=rival)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("slopes",type=Path,help="JSON list of positive quoted rational slopes")
    p.add_argument("result",type=Path)
    p.add_argument("--bits",type=int,default=28)
    p.add_argument("--decision",action="store_true")
    args=p.parse_args()
    insist(not args.result.exists(),"use a fresh result path")
    answer=solve(load(args.slopes),args.bits,args.decision)
    save(args.result,answer)
    print("unit",answer["unit"],"entries inspected",answer["inspected"])
