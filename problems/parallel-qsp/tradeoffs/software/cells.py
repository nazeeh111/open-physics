"""Two-bin proposals from independent local Vandermonde laws.

All choices use integers. Proxies, the local law and the evaluation grid
are proposal devices only. The product, norms and implementation are
verified separately on the original disks. This is a short-cell variant,
not the large quadrature construction in the asymptotic theorem.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
import argparse

from check import insist, load, verify, individual, polynomial, target, root_list, summary
from poly import save
from compact import group, filters


def dist2(a, b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2


def sites(points):
    """Separate even coincident centers, staying strictly in the upper half-plane."""
    n = len(points)
    scale = 1024*(n//2)**3
    stride = n+1
    return scale*stride, [(round(x*scale)*stride+i, (round(y*scale)+1)*stride)
                          for i, (x, y, _) in enumerate(points, 1)]


def probes(q, scale):
    """Rational circle coordinates. Integer probes have a common denominator."""
    m = 4*q
    return [(round(Q(2*m*i*scale, m*m+i*i)), 0) for i in range(-m, m+1)]


def configurations(z, ids, sign):
    """Local subsets with nearly Vandermonde weights on integer sites.

    At odd size add one auxiliary point above the cell. Fix its color so
    the true net count is sign. At even size the sign must be zero.
    """
    n = len(ids)
    insist(sign in (-1, 0, 1) and n%2 == abs(sign), "cell sign")
    a = [z[i] for i in ids]
    if sign:
        width = max(1, a[-1][0]-a[0][0], max(y for x,y in a))
        a.append(((a[0][0]+a[-1][0])//2, 4*width))
    for left in combinations(range(n), (n+sign)//2):
        right = tuple(i for i in range(n) if i not in left)
        both = (left+((n,) if sign < 0 else ()), right+((n,) if sign > 0 else ()))
        mass2 = prod(dist2(a[i], a[j]) for row in both for i,j in combinations(row, 2))
        insist(mass2 > 0, "auxiliary collision")
        yield isqrt(mass2 << 64), tuple(ids[i] for i in left), tuple(ids[i] for i in right)


def partition(order, width, split):
    """Cut fixed ranks. Alternate signs on odd cells with at most two reversals."""
    cells = [order[i:i+width] for i in range(0, len(order), width)]
    count = sum(len(row)%2 for row in cells)
    insist(count%2 == 0, "odd total")
    # Reversing an even prefix and suffix preserves the two bin sizes.
    end = min(count//4, 1)*2 if split else 0
    seen = 0
    for row in cells:
        sign = 0
        if len(row)%2:
            sign = (-1)**seen
            if seen < end or seen >= count-end:
                sign = -sign
            seen += 1
        yield row, sign


def score(z, grid, cells, tilt=1):
    """Choose one configuration at a time by exact conditional means.

    The objective is sum_x (A(x)+B(x)), where A and B are the two
    products of squared distances raised to 'tilt'. Denominators common
    to all candidate partitions remain suppressed.
    """
    insist(type(tilt) is int and tilt >= 1 and grid, "evaluation power")
    insist(sorted(i for ids,_ in cells for i in ids) == list(range(len(z)))
           and sum(s for _,s in cells) == 0, "invalid cell cover")
    values = [[dist2(p, x)**tilt for x in grid] for p in z]
    def vector(indices):
        return [prod(values[i][j] for i in indices) for j in range(len(grid))]
    def choices(ids, sign):
        return [(mass, left, right, vector(left)+vector(right))
                for mass, left, right in configurations(z, ids, sign)]
    options = [choices(*cell) for cell in cells]
    size = len(grid)*2
    def means(rows):
        return [sum(mass*r[i] for mass, _, _, r in rows) for i in range(size)]
    suffix = [[1]*size]
    def mul(a,b):
        return [x*y for x,y in zip(a,b,strict=True)]
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b,strict=True))
    for rows in reversed(options):
        suffix.append(mul(suffix[-1],means(rows)))
    initial = Q(sum(suffix.pop()), prod(sum(x[0] for x in rows) for rows in options))
    fixed = [1]*size
    a, b = [], []
    for rows in options:
        outside = mul(fixed, suffix.pop())
        prices = [dot(outside, r) for _, _, _, r in rows]
        i = min(range(len(rows)), key=prices.__getitem__)
        insist(prices[i]*sum(row[0] for row in rows) <= sum(
            value*row[0] for value,row in zip(prices,rows)), "mean increased")
        _, left, right, response = rows[i]
        fixed = mul(fixed, response)
        a.extend(left)
        b.extend(right)
    insist(not suffix and len(a) == len(b) and sum(fixed) <= initial, "conditional mean")
    return sorted([sorted(a), sorted(b)]), initial, sum(fixed)


def improve(z, grid, groups):
    """Steepest improving exchange for the product of the two grid maxima.

    No division is used to compare an exchange against the incumbent.
    Each division used for updating node products is exact.
    """
    values = [[dist2(p, x) for x in grid] for p in z]
    insist(all(min(row) > 0 for row in values), "pole at a probe")
    a, b = [list(width) for width in groups]
    def vector(indices):
        return [prod(values[i][j] for i in indices) for j in range(len(grid))]
    u, v = vector(a), vector(b)
    start = price = max(u)*max(v)
    swaps = 0
    for _ in range(2*len(z)):
        chosen = None
        # The highest values are cheap lower probes for the new maxima.
        first = sorted(range(len(grid)), key=lambda j: -max(u[j],v[j]))
        def divided(f, row):
            return {i: [x//d for x,d in zip(f,values[i])] for i in row}
        left, right = divided(u,a), divided(v,b)
        for i in a:
            li, vi = left[i], values[i]
            for j in b:
                rj, vj = right[j], values[j]
                hi = hj = 0
                for t in first:
                    hi, hj = max(hi,li[t]*vj[t]), max(hj,rj[t]*vi[t])
                    if hi*hj >= price:
                        break
                else:
                    price, chosen = hi*hj, (i,j)
        if chosen is None:
            break
        i,j = chosen
        a[a.index(i)], b[b.index(j)] = j,i
        u = [x*y for x,y in zip(left[i],values[j])]
        v = [x*y for x,y in zip(right[j],values[i])]
        swaps += 1
    insist(max(vector(a))*max(vector(b)) == price <= start, "exchange price")
    return sorted((sorted(a),sorted(b))), price, swaps


def proposals(points, all_seeds=False):
    n = len(points)
    insist(n > 0 and not n%2, "need two equal bins")
    q = n//2
    scale, z = sites(points)
    grid = probes(q, scale)
    order = sorted(range(n), key=z.__getitem__)
    trials = {}
    for width, split, tilt in [(2,False,1),(3,False,1),(3,True,1),(6,False,1),(6,False,2)]:
        cells = list(partition(order,width,split))
        item = score(z,grid,cells,tilt)[0]
        tag = f"cells-{width}"+("-flip" if split else "")+("-fourth" if tilt == 2 else "")
        trials[tag] = item
    if all_seeds:
        return trials
    def price(bins):
        return prod(max(prod(dist2(z[i],x) for i in row) for x in grid) for row in bins)
    best = min(trials, key=lambda name: price(trials[name]))
    winners = {best: trials[best]}
    distinct = {tuple(tuple(row) for row in v): v for v in trials.values()}
    row, _, _ = min((improve(z,grid,v) for v in distinct.values()),key=lambda u:u[1])
    winners["cells-swap"] = row
    return winners


def check_selected_filters(f, pts, proof):
    """Bind the selected cell allocation to its actual rounded coefficients.

    A valid product for a different partition of the same polynomial
    could otherwise pass a response-only check. Norm proof trees need
    not coincide. verify() separately checks them and the residual.
    """
    name = proof["choice"]
    def upper(row):
        label = ",".join(map(str,row))
        return individual(pts,row,proof["norms"][label])[1]
    expected = filters(f,pts,proof["bins"][name],upper)
    def payload(program):
        return (Q(program["amplitude"]),
                tuple((tuple(map(Q,r["real"])),tuple(map(Q,r["imag"])))
                      for r in program["factors"]))
    insist(payload(expected)==payload(proof["compiled"]), "stale cell implementation")


def extend(inp, old, bits=24):
    report = verify(inp,old)
    k, q, _ = target(inp)
    insist(k == 2 and old["kind"] == "product", "two-bin product needed")
    f = polynomial(old["polynomial"], 4*q)
    pts = root_list(f,old["roots"])
    insist(len(pts) == 2*q, "cells require saturation")
    rows = proposals(pts)
    if "cells-swap" in old["bins"]:
        insist(all(old["bins"].get(k)==v for k,v in rows.items()), "changed cell proposal")
        if old["choice"] in rows:
            check_selected_filters(f,pts,old)
        return old
    proof = dict(old, bins=dict(old["bins"]), norms=dict(old["norms"]))
    choice = old["choice"]
    cost = report["amplitude"][1]
    cache = {}
    def upper(row):
        label = ",".join(map(str,row))
        if label not in cache:
            if label not in proof["norms"]:
                _, _, proof["norms"][label] = group(pts,row,bits)
            cache[label] = individual(pts,row,proof["norms"][label])[1]
        return cache[label]
    for name, partition_ in rows.items():
        insist(name not in proof["bins"], "reserved cell label")
        proof["bins"][name] = partition_
        cand = f[-1]*prod(upper(row) for row in partition_)
        if cand < cost:
            choice, cost = name, cand
    if choice != old["choice"]:
        proof["compiled"] = filters(f,pts,proof["bins"][choice],upper)
    proof["choice"] = choice
    proof.pop("generation",None)
    insist(verify(inp,proof)["amplitude"][1] <= report["amplitude"][1], "higher certified price")
    return proof


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--resume",type=Path)
    ap.add_argument("--bits",type=int,default=24)
    args = ap.parse_args()
    insist(2 <= args.bits <= 256, "invalid precision")
    insist(args.output.resolve() not in {p.resolve() for p in (args.input,args.resume) if p},
           "output would replace input or checkpoint")
    inp = load(args.input)
    if args.resume:
        old = load(args.resume)
    else:
        from angles import balance
        old = balance(inp,bits=args.bits,compact=True)
    proof = extend(inp,old,args.bits)
    result = verify(inp,proof)
    save(args.output,proof)
    insist(verify(load(args.input),load(args.output)) == result, "save mismatch")
    print(args.output, summary(result))


if __name__ == "__main__":
    main()
