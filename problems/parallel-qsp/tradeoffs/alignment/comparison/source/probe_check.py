"""Read a two-probe certificate over the real interval using rational arithmetic.

The input is a local, trusted-size two-thread inventory. A type [a,h,m]
contributes m copies of (x-a)^2+h. Each h is a squared height.
No constructor, floating-point solver or mesh of sample points is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, gcd, prod
from pathlib import Path
import hashlib
import json

FORMAT = "probe-prices-1"


def need(ok, error):
    if not ok:
        raise ValueError(error)


def unique(items):
    result = dict(items)
    need(len(result) == len(items), "duplicate key")
    return result


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def fingerprint(doc):
    raw = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def rat(v):
    need(type(v) in (int, str), "rational expected")
    return Q(v)


def inventory(doc):
    need(type(doc) is dict and set(doc) == {"k", "types"} and
         type(doc["k"]) is int and doc["k"] == 2, "expected two threads")
    need(type(doc["types"]) is list and len(doc["types"]) > 0, "empty inventory")
    table = []
    for item in doc["types"]:
        need(type(item) is list and len(item) == 3, "bad type")
        a, h, n = rat(item[0]), rat(item[1]), item[2]
        need(type(n) is int and n > 0 and h >= 0, "multiplicity or squared height")
        table.append((a, h, n))
    size = sum(n for a, h, n in table)
    need(size % 2 == 0 and size <= 100000, "expected even degree at most 100000")
    return table


def price(table, row, t):
    return prod((((t-a)**2+h)**n for (a,h,_), n in zip(table, row, strict=True)), start=Q(1))


def multiply(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def cover(poly, left, right, levels=10):
    """Prove nonnegativity in Bernstein form, including both endpoints."""
    need(type(poly) in (list,tuple) and poly and
         all(type(x) in (int,Q) for x in (*poly,left,right)), "exact polynomial and endpoints")
    poly = [Q(x) for x in poly]
    left,right = Q(left),Q(right)
    if left == right:
        need(sum(u*left**i for i,u in enumerate(poly)) >= 0, "point cover")
        return 1
    need(left < right, "interval order")
    n = len(poly)-1
    # Write in powers of (t-left)/(right-left) before basis change.
    powers = [(right-left)**k*sum(poly[j]*comb(j,k)*left**(j-k)
                                   for j in range(k,n+1)) for k in range(n+1)]
    c = [sum(powers[k]*comb(i,k)/comb(n,k) for k in range(i+1)) for i in range(n+1)]

    def split(row, d):
        if min(row) >= 0:
            return 1
        need(d > 0 and min(row[0],row[-1]) >= 0, "unproved continuous maximum")
        l, r = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(a+b)/2 for a,b in zip(row,row[1:])]
            l.append(row[0])
            r.append(row[-1])
        return split(l,d-1)+split(r[::-1],d-1)
    return split(c,levels)


def envelope(table, counts, packets, lo, t, hi):
    """Packets share a common polynomial. Each also has one further quadratic."""
    need(lo <= t <= hi, "peak outside its half")
    n = sum(counts)
    need(type(packets) is int and 1 <= packets <= n, "invalid packet count")
    terms = [[a*a+h,-2*a,Q(1)] for a,h,_ in table]
    # A single packet always means the whole product.
    if packets == 1:
        common = counts
        singles = [0]*len(counts)
    else:
        # Repeated common terms use whole blocks of 'packets' occurrences.
        common, singles = zip(*(divmod(v,packets) for v in counts))
        need(sum(singles) == packets, "invalid grouping")
    need(sum(common) <= 96, "packet degree limit")
    W = [Q(1)]
    for coeff, multiplicity in zip(terms, common, strict=True):
        for _ in range(multiplicity):
            W = multiply(W, coeff)
    W0 = price(table, common, t)
    need(W0 > 0, "zero packet at anchor")
    # AM-GM reduces the normalized product to one polynomial of small degree.
    mean = [Q(1)] if packets == 1 else [Q(0)]*3
    if packets > 1:
        for j, count in enumerate(singles):
            if count:
                a,h,_ = table[j]
                q0 = (t-a)**2+h
                need(q0 > 0, "zero individual factor at anchor")
                for k in range(3):
                    mean[k] += terms[j][k]*count/(packets*q0)
    diff = [-x for x in multiply(W, mean)]
    diff[0] += W0
    return cover(diff,lo,t) + cover(diff,t,hi), len(diff)-1


def threshold(counts, scores):
    """Every equal split has one side with at least this score."""
    q = sum(counts)//2
    s = sum(n*w for n,w in zip(counts,scores,strict=True))
    step = gcd(*(w-scores[0] for w in scores)) or 1
    origin = q*scores[0]
    return origin+step*((s-2*origin+2*step-1)//(2*step))


def remainder_floor(rows, b, d, target):
    """All subsets are admitted here, including the empty set.

    A state for remainder r holds min R/b^floor(score/d).
    Use a common denominator so that transitions need only integers.
    """
    A,B = b.numerator,b.denominator
    den = 1
    states = {0:1}
    for ratio,score,count in rows:
        j,r = divmod(score,d)
        scaled = ratio/b**j
        if not r and scaled == 1:
            continue
        x,y = scaled.numerator,scaled.denominator
        p = y*A
        u,v = x*A,x*B
        den *= p**count
        for _ in range(count):
            new = {k:t*p for k,t in states.items()}
            for k,t in states.items():
                hit = k+r
                value = t*(v if hit>=d else u)
                hit %= d
                if hit not in new or value < new[hit]:
                    new[hit] = value
            states = new
    return min(Q(value,den)*b**(-((k-target)//d)) for k,value in states.items())


def verify(doc, proof):
    table = inventory(doc)
    need(type(proof) is dict and set(proof) ==
         {"format","input","points","base","power","scores","take","packets","method"}, "certificate fields")
    need(proof["format"] == FORMAT and proof["input"] == fingerprint(doc), "input or version")
    need(type(proof["points"]) is list and len(proof["points"]) == 2, "probe pair")
    l,r = map(rat,proof["points"])
    need(-1 <= l <= 1 and -1 <= r <= 1 and l != r, "probes")
    b,d = rat(proof["base"]), proof["power"]
    need(b > 1 and type(d) is int and 1 <= d <= 256, "base or power")
    s, first, packets = proof["scores"], proof["take"], proof["packets"]
    n = [t[2] for t in table]
    need(type(s) is list and len(s) == len(n) and
         all(type(z) is int and abs(z) <= 100000 for z in s), "scores")
    target = threshold(n,s)
    need(type(first) is list and len(first) == len(n) and
         all(type(k) is int and 0 <= k <= m for k,m in zip(first,n))
         and sum(first)*2 == sum(n), "row")
    second = [m-k for m,k in zip(n,first)]
    need(type(packets) is list and len(packets) == 3, "packet layout")
    factors = []
    for (a,h,m), w in zip(table,s):
        x,y = (l-a)**2+h, (r-a)**2+h
        need(min(x,y)>0, "both probes must avoid roots")
        factors.append((y/x,w,m))
    u, v, full = [(price(table,k,l),price(table,k,r)) for k in [first,second,n]]
    need(all(x*y==z for x,y,z in zip(u,v,full)), "occurrence identity")
    need(u[1] >= u[0] and v[0] >= v[1], "witness direction")
    raw = u[1]*v[0]
    if proof["method"] == "product":
        bound = b**target * prod(min(Q(1),r**d/b**w)**m for r,w,m in factors)
        need((raw/full[0])**d == bound, "gap in product proof")
    else:
        need(proof["method"] == "remainders", "unknown method")
        need(raw/full[0] == remainder_floor(factors,b,d,target), "gap in remainder proof")
    leaves = 0
    degree = 0
    low,high = sorted([l,r])
    mid = (low+high)/2
    for row,k in zip([first,second,n],packets):
        for x0,t,x1 in [(-1,low,mid),(mid,high,1)]:
            count,deg = envelope(table,row,k,x0,t,x1)
            leaves += count
            degree = max(degree, deg)
    return {"squared":raw/max(full),"amplitude_degree":sum(n),
            "intervals":leaves,"degree_in_cover":degree}


def print_report(report):
    x = report["squared"]
    data = dict(report, squared=[hex(x.numerator),hex(x.denominator)])
    print(json.dumps(data,sort_keys=True))


if __name__ == "__main__":
    pa = ArgumentParser(description=__doc__)
    pa.add_argument("input",type=Path)
    pa.add_argument("proof",type=Path)
    args = pa.parse_args()
    print_report(verify(read(args.input),read(args.proof)))
