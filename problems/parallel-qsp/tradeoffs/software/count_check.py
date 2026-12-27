"""Replay a two-bin count tree with integer pricing, without the optimizer."""
from argparse import ArgumentParser
from functools import lru_cache
from math import comb, prod
from pathlib import Path

from check import insist, load, nat, polynomial, rational, root_list, target, verify

BITS = 40
GRID = 1 << 42


def lower_log(a, b):
    """A lower bound for 2**BITS times log2(a/b), by directed squaring."""
    insist(a > 0 and b > 0, "nonpositive log argument")
    e = a.bit_length()-b.bit_length()
    a <<= max(0,-e)
    b <<= max(0,e)
    if a < b:
        a *= 2
        e -= 1
    unit = 1 << (BITS+48)
    s = a*unit//b
    # a/b after the exact exponent reduction belongs to [1,2).
    # With current represented lower mantissa s/unit, the next bit
    # subtracts a power of 2 only if the squared lower bound allows it.
    for _ in range(BITS):
        e *= 2
        s = s*s//unit
        if s >= 2*unit:
            s //= 2
            e += 1
    return e


def bound_column(points):
    """Take lower bounds at grid point t/GRID for all squared distances."""
    boxes = []
    for x,y,r in points:
        d = max(GRID,x.denominator,y.denominator,r.denominator)
        insist(all(d % z.denominator == 0 for z in (x,y,r)), "non-dyadic root data")
        boxes.append((int(d*x), max(0,int(d*(y-r)))**2, int(d*r), d))

    @lru_cache(maxsize=8192)
    def column(t):
        insist(type(t) is int and abs(t) <= GRID, "probe outside interval")
        values = []
        for x,h2,r,d in boxes:
            v = max(0,abs(t*(d//GRID)-x)-r)**2+h2
            values.append(lower_log(v,d*d))
        return tuple(values)
    return column


def target_tick(result, leading, factor):
    x = result["amplitude"][1]/(leading*factor)
    return -lower_log(x.denominator,x.numerator)


def identities(proof, order):
    """Recognize the chosen partition up to bin exchange and repeated roots.

    Equal tags name copies of the same object within a certified layer.
    Equality of overlapping enclosures from different layers is never assumed.
    """
    rows = proof["bins"][proof["choice"]]
    tags = [(j,i) for j,entry in enumerate(proof["roots"])
            for i,(_,y,_) in enumerate(entry["upper"])
            for _ in range(entry["multiplicity"] if y else entry["multiplicity"]//2)]

    def signature(ids):
        return sorted(tags[i] for i in ids)

    accepted = [signature(row) for row in rows]

    def matches(ids):
        return signature(order[i] for i in ids) in accepted

    def whole(groups):
        # In each group all the allowed c-subsets have the same multiset
        # exactly when the count is forced or all the tags are equal.
        for a,b,c in groups:
            if 0 < c < b-a and any(tags[order[i]]!=tags[order[a]] for i in range(a+1,b)):
                return False
        return matches(i for a,b,c in groups for i in range(a,a+c))

    return matches,whole


def audit(inp, proof, cert, partial=False):
    """With partial=True pending leaves are counted but never certify a factor."""
    base = verify(inp,proof)
    k,q,_ = target(inp)
    insist(k == 2 and proof["kind"] == "product", "two-bin product required")
    p = polynomial(proof["polynomial"],4*q)
    points = root_list(p,proof["roots"])
    n = len(points)
    insist(n == 2*q, "full degree required")
    insist(type(cert) is dict and set(cert) == {"order","tree","factor"}, "count fields")
    order = cert["order"]
    insist(type(order) is list and sorted(nat(i) for i in order) == list(range(n)),
           "index permutation")
    factor = rational(cert["factor"])
    insist(factor >= 1, "invalid factor")
    price = target_tick(base,p[-1],factor)
    col = bound_column([points[i] for i in order])
    matches,whole = identities(proof,order)
    stats = dict(nodes=0,tests=0,mixed=0,selected=0,pending=0,priced=0,unresolved=0)

    def get(t):
        insist(type(t) is int and abs(t) <= GRID,"probe outside interval")
        return col(t)

    def visit(groups,node):
        stats["nodes"] += 1
        ways = prod(comb(b-a,c) for a,b,c in groups)
        if node is None:
            insist(partial, "incomplete count tree")
            stats["pending"] += ways
            return
        if type(node) is int and node == -1:
            insist(partial and ways==1, "unresolved terminal assignment")
            stats["pending"] += 1
            stats["unresolved"] += 1
            return
        if type(node) is int and node == 0:
            insist(whole(groups), "nonterminal or unselected identity")
            stats["selected"] += ways
            return
        insist(type(node) is list and node, "invalid tree node")
        if node[0] in ("test","except"):
            insist(len(node) >= 4 and len(node)%3 == 1, "price mixture")
            weights = [nat(w,1) for w in node[3::3]]
            xcols = [get(t) for t in node[1::3]]
            ycols = [get(t) for t in node[2::3]]
            def add(cols):
                return [sum(w*z for w,z in zip(weights,row)) for row in zip(*cols)]
            x,y = add(xcols),add(ycols)
            total = sum(y)
            chosen,gaps = [],[]
            for a,b,c in groups:
                pairs = sorted((x[i]-y[i],i) for i in range(a,b))
                total += sum(v for v,_ in pairs[:c])
                chosen.extend(i for _,i in pairs[:c])
                if 0<c<b-a:
                    gaps.append(pairs[c][0]-pairs[c-1][0])
            if node[0]=="except":
                insist(matches(chosen), "invalid minimizing exception")
                insist(gaps and ways>1, "no alternate assignment")
                total += min(gaps)
                stats["selected"] += 1
                ways -= 1
            insist(total >= price*sum(weights), "insufficient price")
            stats["tests"] += 1
            stats["mixed"] += int(len(weights)>1)
            stats["priced"] += ways
            return
        insist(len(node) >= 4, "missing split")
        j,mid = nat(node[0]),nat(node[1])
        insist(j < len(groups),"bad group index")
        a,b,c = groups[j]
        insist(a < mid < b and 0 < c < b-a, "invalid count split")
        counts = range(max(0,c-(b-mid)),min(c,mid-a)+1)
        insist(len(counts)==len(node)-2, "incomplete count branches")
        for d,child in zip(counts,node[2:]):
            visit(groups[:j]+[(a,mid,d),(mid,b,c-d)]+groups[j+1:],child)

    visit([(0,1,1),(1,n,q-1)],cert["tree"])
    count = comb(n-1,q-1)
    insist(stats["selected"]+stats["priced"]+stats["pending"]==count, "coverage mismatch")
    return dict(stats,partitions=count,ratio_sq=factor if stats["pending"]==0 else None,
                for_object=base["optimality_for"])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for arg in ("input","product","tree"):
        p.add_argument(arg,type=Path)
    p.add_argument("--partial",action="store_true")
    a = p.parse_args()
    print(audit(load(a.input),load(a.product),load(a.tree),a.partial))
