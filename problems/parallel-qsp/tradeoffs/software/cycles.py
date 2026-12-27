"""Search cyclic transfers of equal-size groups among distinct bins.

The finite grid only proposes changes. The separate decision on a
continuous improvement uses the input's indexed root enclosures.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path

from check import insist, load, polynomial, root_list, target, verify, individual
from compact import group, filters
from poly import save


def grid_table(points, q, density):
    """Common denominator, with squared distances rounded down."""
    scale = 1 << 40
    m = q*density
    probes = [round(Q(2*m*i*scale,m*m+i*i)) for i in range(-m,m+1)]
    table = []
    for a,b,r in points:
        x,y = round(a*scale),round(b*scale)
        e = 1-((-r*scale)//1)
        table.append([max(0,abs(t-x)-e)**2+max(0,y-e)**2 for t in probes])
    return scale, probes, table


def graph(groups, table, size):
    """An arc pays for the bin it enters after replacing its outgoing group."""
    def response(row):
        if not row:
            return [1]*len(table[0])
        return [prod(a) for a in zip(*(table[j] for j in row))]
    prices = [max(response(row)) for row in groups]
    insist(min(prices)>0,"grid lower bound is zero")
    by_bin, labels, heads, tails = [], [], [], []
    for j,row in enumerate(groups):
        start = len(labels)
        for send in combinations(row,size):
            labels.append((j,send))
            heads.append(response(send))
            tails.append(response([i for i in row if i not in send]))
        by_bin.append(range(start,len(labels)))
    costs,loc = [],[]
    for (i,_),send in zip(labels,heads):
        for_cost,for_probe = [],[]
        for (j,_),rest in zip(labels,tails):
            if i==j:
                for_cost.append(None)
                for_probe.append(None)
            else:
                vals = [a*b for a,b in zip(send,rest)]
                top = max(vals)
                for_cost.append(top)
                for_probe.append(vals.index(top))
        costs.append(for_cost)
        loc.append(for_probe)
    return prices,by_bin,labels,costs,loc


def best_cycle(prices, by_bin, labels, costs, length):
    """Exact grid minimum by a directed path DP starting at the least bin."""
    best,denom,path = 1,1,()
    k = len(prices)
    for start in range(k-1):
        stop = min(length,k-start)
        for first in by_bin[start]:
            stage = {(1<<start,first):(1,(first,))}
            for t in range(1,stop+1):
                later = {}
                for (mask,last),(value,steps) in stage.items():
                    if t>=2:
                        price = value*costs[last][first]
                        original = prod(prices[labels[v][0]] for v in steps)
                        if price*denom<best*original:
                            best,denom,path = price,original,steps
                    if t==stop:
                        continue
                    for b in range(start+1,k):
                        if mask & (1<<b):
                            continue
                        idx = mask | (1<<b)
                        for nxt in by_bin[b]:
                            entry = idx,nxt
                            new = value*costs[last][nxt]
                            incumbent = later.get(entry)
                            if incumbent is None or new<incumbent[0]:
                                later[entry] = new,steps+(nxt,)
                stage = later
    return Q(best,denom),[labels[i] for i in path]


def transfer(rows, path):
    out = [list(row) for row in rows]
    for t,(j,send) in enumerate(path):
        for idx in send:
            out[j].remove(idx)
        out[j].extend(path[t-1][1])
    return sorted(sorted(row) for row in out)


def search(rows, points, q, sizes=(1,), length=4, density=8, rounds=8):
    insist(2<=length<=len(rows) and 2<=density and 0<=rounds and sizes and
           all(1<=a<=q for a in sizes),"cycle search parameters")
    scale, probes, table = grid_table(points,q,density)
    record = []
    for _ in range(rounds):
        offers = []
        for size in sizes:
            graph_data = graph(rows,table,size)
            offers.append(best_cycle(*graph_data[:4],length))
        ratio,path = min(offers,key=lambda u:u[0])
        if not path:
            break
        rows = transfer(rows,path)
        record.append((ratio,path))
    return rows,record


def extend(inp,old,sizes=(1,),length=None,density=12,rounds=6,bits=28):
    """Add at most one allocation and its norm bounds to the checkpoint."""
    before=verify(inp,old)
    k,q,_=target(inp)
    insist(old["kind"]=="product","direct product required")
    f=polynomial(old["polynomial"],2*k*q)
    pts=root_list(f,old["roots"])
    insist(len(pts)==k*q,"cycles require full degree")
    rows=old["bins"][old["choice"]]
    insist(sorted(rows)==rows and all(sorted(row)==row for row in rows),"noncanonical bins")
    length=min(k,4) if length is None else length
    sizes=sorted(set(sizes))
    if old["choice"].startswith("cycles-"):
        from cells import check_selected_filters
        check_selected_filters(f,pts,old)
    result,record=search(rows,pts,q,sizes,length,density,rounds)
    if result in old["bins"].values():
        return old,record
    tag=next("cycles-"+str(i) for i in range(1,len(old["bins"])+2)
             if "cycles-"+str(i) not in old["bins"])
    new=dict(old,bins=dict(old["bins"]),norms=dict(old["norms"]))
    new["bins"][tag]=result
    cache={}

    def upper(row):
        key=",".join(map(str,row))
        if key not in cache:
            if key not in new["norms"]:
                _,_,new["norms"][key]=group(pts,row,bits)
            cache[key]=individual(pts,row,new["norms"][key])[1]
        return cache[key]
    if f[-1]*prod(upper(row) for row in result) < before["amplitude"][1]:
        new["choice"]=tag
        new["compiled"]=filters(f,pts,result,upper)
    new.pop("generation",None)
    after=verify(inp,new)
    insist(after["amplitude"][1]<=before["amplitude"][1],"regression in upper bound")
    return new,record


def certificate(inp,proof,sizes,length,density):
    """Supply a lower probe for every directed transfer with specified sizes."""
    import cycle_check
    k,q,_=target(inp)
    f=polynomial(proof["polynomial"],2*k*q)
    pts=root_list(f,proof["roots"])
    rows=proof["bins"][proof["choice"]]
    scale,probes,table=grid_table(pts,q,density)
    insist(scale==cycle_check.SCALE,"probe units")
    cert=dict(rows=rows,sizes=sorted(set(sizes)),length=length,probes=[])
    for a in cert["sizes"]:
        *_,loc=graph(rows,table,a)
        cert["probes"].append([probes[n] for row in loc for n in row if n is not None])
    _,bounds=cycle_check.neighborhood(inp,proof,cert)
    cert["lower"]=[str(b) for b in bounds]
    return cert


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for a in ("input","checkpoint","output"):
        ap.add_argument(a,type=Path)
    ap.add_argument("--certificate",type=Path,help="also bound all cycles at the final allocation")
    ap.add_argument("--sizes",nargs="+",type=int,default=[1],help="outgoing roots per bin")
    ap.add_argument("--length",type=int,help="maximum number of bins, default min(k,4)")
    ap.add_argument("--density",type=int,default=12)
    ap.add_argument("--rounds",type=int,default=6)
    ap.add_argument("--bits",type=int,default=28)
    args=ap.parse_args()
    files=[args.input,args.checkpoint,args.output]
    if args.certificate:
        files.append(args.certificate)
    insist(len(set(p.resolve() for p in files))==len(files),"use distinct files")
    insist(2<=args.bits<=256,"invalid precision")
    inp=load(args.input)
    length=min(inp["k"],4) if args.length is None else args.length
    old=load(args.checkpoint)
    new,record=extend(inp,old,args.sizes,length,args.density,args.rounds,args.bits)
    result=verify(inp,new)
    save(args.output,new)
    saved=load(args.output)
    insist(verify(load(args.input),saved)==result,"save mismatch")
    from report import decimal
    print("Grid moves",len(record),"selected",result["choice"],
          "upper squared cost",decimal(result["amplitude"][1]),flush=True)
    if args.certificate:
        from cycle_check import audit
        cert=certificate(inp,saved,args.sizes,length,args.density)
        save(args.certificate,cert)
        _,bounds=audit(load(args.input),load(args.output),load(args.certificate))
        print("New/old squared cost lower bounds",[(a,decimal(b,lower=True))
              for a,b in zip(cert["sizes"],bounds)])


if __name__=="__main__":
    main()
