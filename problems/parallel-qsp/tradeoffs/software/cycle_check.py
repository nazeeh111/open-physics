"""Independent continuous lower bounds for all specified cyclic exchanges.

An arc bound uses only the input's root disks, a rational probe and the
incumbent norm witnesses. The path recurrence does not call the search.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from math import prod

from check import insist, load, verify, individual, target, root_list, polynomial

UNIT = 1 << 42
SCALE = 1 << 40


def minimum(vertices, weight, length):
    """Find the minimum truncated at 1. Each edge is in units of 2**-42.

    Build suffixes ending in the largest bin. For a fixed subset and end
    vertex every partial path has the same number of edges.
    """
    best = [UNIT**d for d in range(length+1)]
    for top in range(1,len(vertices)):
        for anchor in vertices[top]:
            tails = {(0,anchor):1}
            for _ in range(1,min(length,top+1)):
                now = {}
                for (mask,dest),val in tails.items():
                    for group in range(top):
                        if (mask>>group)&1:
                            continue
                        newmask = mask|(1<<group)
                        for nxt in vertices[group]:
                            key = newmask,nxt
                            price = weight[nxt][dest]*val
                            if key not in now or price<now[key]:
                                now[key]=price
                for (mask,v),val in now.items():
                    size=mask.bit_count()+1
                    best[size]=min(best[size],weight[anchor][v]*val)
                tails = now
    return min(Q(best[d],UNIT**d) for d in range(2,length+1))


def neighborhood(inp, proof, cert):
    """Recompute a lower bound for each group size at the selected assignment."""
    rec = verify(inp,proof)
    k,q,_ = target(inp)
    insist(proof["kind"]=="product","direct product required")
    pts = root_list(polynomial(proof["polynomial"],2*k*q),proof["roots"])
    length, sizes = cert["length"],cert["sizes"]
    insist(len(pts)==k*q and type(length) is int and 2<=length<=k
           and type(sizes) is list and sizes and all(type(a) is int and
           1<=a<=q for a in sizes) and sizes==sorted(set(sizes)), "neighborhood shape")
    rows = proof["bins"][proof["choice"]]
    insist(rows==cert["rows"] and sorted(rows)==rows and all(sorted(row)==row for row in rows),
           "wrong incumbent rows")
    upper = [individual(pts,row,proof["norms"][",".join(map(str,row))])[1] for row in rows]
    insist(min(upper)>0,"zero row bound")
    support = cert["probes"]
    insist(len(support)==len(sizes),"missing probe table")
    # Lower distance to the enclosing dyadic rectangle also lower-bounds
    # distance to the true point, irrespective of the generator's grid.
    boxes = []
    for x,y,r in pts:
        boxes.append((((x-r)*SCALE)//1,-((-(x+r)*SCALE)//1),
                      max(0,((y-r)*SCALE)//1)))
    values = {}

    def bound(row,num):
        insist(type(num) is int and -SCALE<=num<=SCALE,"invalid probe")
        if num not in values:
            values[num]=[max(a-num,num-b,0)**2+c*c for a,b,c in boxes]
        return prod(values[num][i] for i in row)

    output = []
    for a,probes in zip(sizes,support,strict=True):
        nodes, by_bin = [],[]
        for b,row in enumerate(rows):
            start=len(nodes)
            nodes.extend((b,send,tuple(x for x in row if x not in send))
                         for send in combinations(row,a))
            by_bin.append(range(start,len(nodes)))
        insist(len(probes)==sum(len(v)*(len(nodes)-len(v)) for v in by_bin),
               "wrong number of arc witnesses")
        table=[]
        idx=0
        scale=SCALE**(2*q)
        for i,send,_ in nodes:
            arc=[]
            for j,_,keep in nodes:
                if i==j:
                    arc.append(None)
                    continue
                cost=bound(keep+send,probes[idx])
                idx+=1
                arc.append((cost*UNIT*upper[j].denominator)//(scale*upper[j].numerator))
            table.append(arc)
        output.append(minimum(by_bin,table,length))
    return rec,output


def audit(inp,proof,cert):
    rec,ratios=neighborhood(inp,proof,cert)
    insist([str(r) for r in ratios]==cert["lower"],"incorrect cycle lower bound")
    return rec,ratios


def main():
    ap=ArgumentParser(description=__doc__)
    for x in ("input","product","certificate"):
        ap.add_argument(x,type=Path)
    args=ap.parse_args()
    c=load(args.certificate)
    rec,ratios=audit(load(args.input),load(args.product),c)
    print("Selected",rec["choice"],"maximum cycle length",c["length"])
    for a,price in zip(c["sizes"],ratios):
        print("Group size",a,"new/old squared cost at least",price)


if __name__=="__main__":
    main()
