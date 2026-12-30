#!/usr/bin/env python3
"""Independent finite diagnostics for the angular-count proof.

Run from the manuscript directory with python3 -B software/check.py.
No result uses an assertion that optimization can disable.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import fsum, pi, sin
from pathlib import Path
from random import Random

from mesh import allowed, decode, optimize, table

HERE = Path(__file__).resolve().parent.parent


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def invalid():
    malformed = (
        '{"k":2,"roots":["010"]}',
        '{"k":2,"roots":{"000":4,"010":1}}',
        '{"k":2,"roots":[[0,0,0]],"roots":[[1,1,0]]}',
        '{"k":2,"k":3,"roots":[[0,0,0]]}',
        '{"k":2,"roots":[[0,1]]}',
        '{"k":2,"roots":[[1,0,0]]}',
        '{"k":2,"roots":[]}',
        '{"k":true,"roots":[[0,0,0]]}',
        '{"k":2,"roots":[[0,0,0.1]]}',
        '{"k":2,"roots":[[0,0,"1/0"]]}',
        '{"k":2,"roots":[[0,0,-1]]}',
        '{"k":2,"roots":[[0,0,0]],"counts":[9]}',
    )
    for raw in malformed:
        try:
            optimize(decode(raw))
        except (ValueError,ZeroDivisionError):
            continue
        raise ArithmeticError(("Unexpected acceptance", raw))
    print("Malformed inputs rejected",len(malformed))


def boxes():
    expected = {"example":("3/2","1/10",2), "boxes":("153/100","51/500",2),
                "chebyshev1":("1","1/12",1), "chebyshev2":("1","1/12",2)}
    for name, values in expected.items():
        case = json.loads((HERE / "cases" / (name + ".json")).read_text(encoding="utf-8"))
        out = optimize(case)
        opt = out["mesh"]
        check((opt["D_over_pi"],opt["g_over_pi"],opt["m"]) == values, name)
        print(name, "widths/pi", out["widths_over_pi"], "D/pi", opt["D_over_pi"])
    check(allowed(F(113,355)) and not allowed(F(106,333)), "Machin bracket")
    # Test the output by testing all open pieces between consecutive endpoint
    # events and all events themselves. Integer data make half-ticks sufficient.
    seed = Random(347091)
    ticks = 48
    count = 0
    for n in range(1,17):
        for rep in range(32):
            k = 2 + rep % 5
            rows = []
            for j in range(n):
                l = seed.randrange(ticks+1) if rep%2 else (2*j+1)*ticks//(2*n)
                u = min(ticks, l + seed.randrange(6))
                b = seed.randrange(16) if rep%3 else 0
                rows.append((l,u,b))
            expected = [None]*min(k,n)
            for w in range(1,16): # 15*pi/48 < 1 < 16*pi/48
                least = min(sum(2*l >= t and 2*u <= t+2*w and h <= w for l,u,h in rows)
                            for t in range(0, 2*(ticks-w)+1))
                for i in range(min(least,k)):
                    if expected[i] is None:
                        expected[i] = F(w,ticks)
            actual = table(k, [tuple(F(a,ticks) for a in row) for row in rows])
            check(actual == expected, (rows,k,expected,actual))
            count += 1
    print("Mesh comparisons on a 48-tick lattice", count)


def vertices(n, ones, residual, unit=5):
    for S in combinations(range(n), ones):
        for idx in (set(range(n))-set(S) if residual else (None,)):
            yield tuple(unit if i in S else residual if i == idx else 0 for i in range(n))


def packet_test():
    # Partition the disagreement of two vertices into independent exchanges.
    pairs = orientations = triples = 0
    for n in range(1,7):
        for t in (0,1,2,4):
            for p in range(n+1-int(t>0)):
                vertices_here = list(vertices(n,p,t))
                for a,b in product(vertices_here,repeat=2):
                    pairs += 1
                    diff = [x-y for x,y in zip(a,b)]
                    one = [i for i,d in enumerate(diff) if d==5]
                    neg = [i for i,d in enumerate(diff) if d==-5]
                    groups = list(zip(one,neg))
                    occupied = set(i for pair in groups for i in pair)
                    tail = tuple(i for i,d in enumerate(diff) if d and i not in occupied)
                    if tail:
                        vals = sorted(diff[i] for i in tail)
                        if len(tail)==2:
                            check(vals[0]==-vals[1], vals)
                        else:
                            ref = sorted([t,5-t,-5])
                            check(vals == ref or vals == sorted(-v for v in ref), (a,b,vals))
                            triples += 1
                        groups.append(tail)
                    for options in product((0,1),repeat=len(groups)):
                        result = list(a)
                        for opt,g in zip(options,groups):
                            if opt:
                                for idx in g:
                                    result[idx] = b[idx]
                        check(sum(result)==sum(a) and sorted(result)==sorted(a), (a,b,result))
                        orientations += 1
    print("Ordered vertex pairs", pairs, "with triples", triples, "orientations", orientations)


def margins():
    # Worst-case occupancy exponents in the two square alternatives.
    for original, clearance, subdivision, need in ((1000,200,260,4), (4000,100,160,5)):
        available = original-2*clearance-2*subdivision
        check(available > need+1, available)
    # Compare after arbitrary depths and widths far beyond exp(T).
    # The split error allowance is T per step and T^2 overall.
    transitions = 0
    for j in [*range(2,5001), 1 << 10000, (1 << 10000)+1]:
        for child in (j//2,j-j//2):
            check(j <= 3*child <= 2*j, j)
            for T in (3,4,16,97):
                check(child*T*T + j*T <= j*T*T, (j,child,T))
                check(T**2 <= j*T**16, (j,T))
                transitions += 1
    print("Exact propagation and packing inequalities", transitions)


def ring_test():
    # Only a floating-point diagnostic. Query at the first endpoint. The jth
    # Voronoi cell has width L and center at distance d from the query.
    # Normalize the first moment by its common scale factor.
    rows = []
    for m in (32,128,512,2048,8192):
        d = [2*sin(pi*(i+.5)/(2*m))**2 for i in range(m)]
        sums = []
        for half in (range(m//2),range(m-1,m//2-1,-1)):
            r = 0
            for i in half:
                L = (d[i]+d[i+1])/2 if i==0 else 2-(d[i-1]+d[i])/2 if i==m-1 else (d[i+1]-d[i-1])/2
                moment = -L if r>0 else L
                r += moment
                if d[i]>4*L:
                    sums.append(moment/d[i])
        rows.append((m,fsum(map(abs,sums)),abs(fsum(sums))))
    check(rows[-1][1] > rows[0][1]+8 and all(row[2]<1 for row in rows), rows)
    for m,abs_total,signed in rows:
        print(f"Regions {m:4d}  absolute {abs_total:.6f}  after signs {signed:.6f}")


def lower_test():
    # Bracket the unique horizontal position in (0, 1/10) by integer comparisons.
    # Solve (|1+a|^2/|1-a|^2)^l = (l/(4p))^(2p).
    cases = 0
    for k in (2,3,8,17):
        p = k//2
        l = 100*k-p
        for j in (range(1,l+1) if k==2 else (1,l//2,l)):
            b = F(l+j,4*l)
            def comparison(x):
                ratio = ((1+x)**2+b*b) / ((1-x)**2+b*b)
                return (ratio.numerator**l * (4*p)**(2*p)
                        - ratio.denominator**l * l**(2*p))
            lo,hi = F(0),F(1,10)
            check(comparison(lo)<0<comparison(hi), (k,j))
            for _ in range(18):
                mid = (lo+hi)/2
                if comparison(mid)<0:
                    lo=mid
                else:
                    hi=mid
            check(comparison(lo)<=0<=comparison(hi) and hi-lo< F(1,10**6), (k,j))
            cases += 1
    print("Exact lower-family root brackets", cases)


if __name__ == "__main__":
    invalid()
    boxes()
    packet_test()
    margins()
    ring_test()
    lower_test()
    print("All finite checks passed")
