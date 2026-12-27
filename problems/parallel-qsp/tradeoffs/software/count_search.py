"""Two-bin branch search by counts and mixtures of pairs of probes.

The grid finds probes. Every accepted bound is then checked with integers.
No certificate of completion is issued while an unresolved leaf remains.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from pathlib import Path

from check import insist, load, polynomial, rational, root_list, target, verify
from compact import filters, group
from count_check import audit, identities, bound_column, target_tick, GRID
from poly import save


def sorted_order(points, reverse):
    return sorted(range(len(points)),key=lambda i:points[i][:2],reverse=reverse)


def priced(groups, columns, offer):
    """Value and one minimizer for integer-weighted probe pairs."""
    ytotal = 0
    diff = [0]*groups[-1][1]
    for t,u,w in offer:
        left,right = columns(t),columns(u)
        ytotal += w*sum(right)
        for i in range(len(diff)):
            diff[i] += w*(left[i]-right[i])
    ids = []
    for a,b,c in groups:
        ids.extend(sorted(range(a,b), key=diff.__getitem__)[:c])
    return ytotal+sum(diff[i] for i in ids),ids


def runner(groups, columns, offer, matches, target):
    """Exclude a single minimizing allocation when it is the incumbent."""
    value,ids = priced(groups,columns,offer)
    total = sum(w for _,_,w in offer)*target
    cut = [z for row in offer for z in row]
    if value>=total:
        return ["test"]+cut
    chosen = set(ids)
    if not matches(ids):
        return None
    gaps = []
    for a,b,c in groups:
        if not 0<c<b-a:
            continue
        d = [sum(w*(columns(x)[i]-columns(y)[i]) for x,y,w in offer)
             for i in range(a,b)]
        gaps.append(min(d[i-a] for i in range(a,b) if i not in chosen) -
                    max(d[i-a] for i in range(a,b) if i in chosen))
    if gaps and value+min(gaps)>=total:
        return ["except"]+cut
    return None


def better_allocation(inp, proof, rows, bits=34):
    """Only adopt an improvement after bounding its true norms and compiling."""
    before = verify(inp,proof)
    f = polynomial(proof["polynomial"])
    points = root_list(f,proof["roots"])
    # A smaller upper bound alone does not imply a smaller true cost.
    # Refine the incumbent lower bound in case the input witnesses are coarse.
    from check import individual
    old = proof["bins"][proof["choice"]]
    cache = {tuple(row):group(points,row,bits) for row in old}
    lower = max(before["amplitude"][0],f[-1]*prod(
        individual(points,row,cache[tuple(row)][2])[0] for row in old))
    best = lower
    answer = None
    for pair in rows:
        if pair in proof["bins"].values():
            continue
        for row in pair:
            if tuple(row) not in cache:
                cache[tuple(row)] = group(points,row,bits)
        high = f[-1]*prod(cache[tuple(row)][1] for row in pair)
        if high < best:
            best,answer = high,pair
    if answer is None:
        return proof
    name = next("counts-"+str(j) for j in range(1,len(proof["bins"])+2)
                if "counts-"+str(j) not in proof["bins"])
    norms = {",".join(map(str,row)):cache[tuple(row)][2] for row in answer}
    new = dict(proof,choice=name,bins={**proof["bins"],name:answer},
               norms={**proof["norms"],**norms},
               compiled=filters(f,points,answer,lambda row:cache[tuple(row)][1]))
    new.pop("generation",None)
    result = verify(inp,new)
    insist(result["amplitude"][1] < lower, "strict improvement unproved")
    return new


def explore(inp, proof, factor=Q(1), *, resume=None, reverse=True, split="half",
            budget=3000, density=2, mixes=2, checkpoint=None):
    import numpy as np
    result = verify(inp,proof)
    k,q,_ = target(inp)
    insist(k==2 and proof["kind"]=="product" and factor>=1,"two bins or factor")
    p = polynomial(proof["polynomial"])
    points = root_list(p,proof["roots"])
    n = len(points)
    insist(2*q==n, "full degree required")
    insist(split in ("half","one","wide") and density>=1 and budget>=0 and
           0<=mixes<=5, "count search parameters")
    price = target_tick(result,p[-1],factor)
    order = sorted_order(points,reverse)
    cert = dict(order=order,factor=str(factor),tree=None)
    if resume is not None:
        checked = audit(inp,proof,resume,partial=True)
        insist(resume["order"]==order and rational(resume["factor"])==factor, "different run")
        if not checked["pending"]:
            return resume,checked,[]
        cert = resume
    pts = [points[i] for i in order]
    col = bound_column(pts)
    winning = proof["bins"][proof["choice"]]
    matches,whole = identities(proof,order)
    m = density*n
    probes = []
    for i in range(-m,m+1):
        t = round(Q(2*m*i*GRID,m*m+i*i))
        try:
            col(t)
        except ValueError:
            continue
        probes.append(t)
    for row in winning:
        key = ",".join(map(str,row))
        x = round(rational(proof["norms"][key][0])*GRID)
        try:
            col(x)
        except ValueError:
            continue
        if x not in probes:
            probes.append(x)
    insist(len(probes)>=2,"increase probe density or disk precision")
    # Finite scores propose a pure cut. Exact prices decide all cuts.
    table = np.asarray([col(t) for t in probes],dtype=np.float64)
    # Use fewer candidate pairs on long lists. The proof does not assume
    # that we found the best pair or the best mixture.
    if len(probes)<=512:
        x,y = np.triu_indices(len(probes),1)
        if len(probes)>96:
            keep = ((y-x)<=10) | ((x%5==0)&(y%5==0))
            x,y = x[keep],y[keep]
    else:
        # A local band plus a sparse set of long pairs.
        step = (len(probes)+95)//96
        pairs = [(i,j) for i in range(len(probes))
                 for j in range(i+1,min(i+11,len(probes)))]
        pairs += [(i,j) for i in range(0,len(probes),step)
                  for j in range(i+step,len(probes),step) if j-i>10]
        x,y = np.array(pairs).T
    x,y = np.r_[x,y],np.r_[y,x]
    diff = (table[x]-table[y]).T
    offset = table[y].sum(axis=1)
    @lru_cache(maxsize=max(4,min(256,4000000//max(1,len(x)))))
    def cost(a,b,c):
        if c==0:
            return 0
        if c==b-a:
            return diff[a:b].sum(axis=0)
        return np.partition(diff[a:b],c-1,axis=0)[:c].sum(axis=0)

    def add_cut(groups):
        field = offset.copy()
        for a,b,c in groups:
            field += cost(a,b,c)
        choice = int(field.argmax())
        offer = [(probes[x[choice]],probes[y[choice]],1)]
        amount,ids = priced(groups,col,offer)
        cut = runner(groups,col,offer,matches,price)
        if cut:
            return cut
        # Reprice against the assignment minimizing the last cut.
        # Try convex combinations with the two maximizing probes on it.
        for _ in range(mixes):
            total = sum(w for _,_,w in offer)
            first = table[:,ids].sum(axis=1)
            second = table.sum(axis=1)-first
            t = probes[int(first.argmax())]
            u = probes[int(second.argmax())]
            if first.max()+second.max() < price-1:
                break
            best = amount*8
            move = None
            for v in (4,2,6,1,3,5,7):
                trial = [(a,b,(8-v)*w) for a,b,w in offer]+[(t,u,v*total)]
                value,row = priced(groups,col,trial)
                if value >= price*total*8:
                    return ["test"]+[z for line in trial for z in line]
                if value>best:
                    best,move = value,(trial,row,value)
            if move is None:
                break
            offer,ids,amount = move
            cut = runner(groups,col,offer,matches,price)
            if cut:
                return cut
        return None

    groups0 = [(0,1,1),(1,n,q-1)]
    pending = []
    used = 0
    def expand(groups,node):
        nonlocal used
        if node is not None:
            if node==-1:
                if whole(groups):
                    return 0
                inside = [order[i] for a,b,c in groups if c for i in range(a,b)]
                pending.append(sorted([sorted(inside),sorted(set(order)-set(inside))]))
                return node
            if node==0 or node[0] in ("test","except"):
                return node
            j,mid = node[:2]
        else:
            if used>=budget:
                return None
            used += 1
            if whole(groups):
                return 0
            offer = add_cut(groups)
            if offer is not None:
                return offer
            open_groups = [i for i,(a,b,c) in enumerate(groups) if 0<c<b-a]
            if not open_groups:
                inside = [order[i] for a,b,c in groups if c for i in range(a,b)]
                pair = sorted([sorted(inside),sorted(set(order)-set(inside))])
                # Refine only unresolved terminal pairs with continuous witnesses.
                other = sorted(set(order)-set(inside))
                tests = [round(rational(group(points,r,34)[2][0])*GRID)
                         for r in (sorted(inside),other)]
                try:
                    if priced(groups,col,[(*tests,1)])[0]>=price:
                        return ["test",*tests,1]
                except ValueError:
                    pass
                pending.append(pair)
                return -1
            if split=="wide":
                j = max(open_groups,key=lambda i:groups[i][1]-groups[i][0])
            else:
                j = open_groups[0]
            a,b,_ = groups[j]
            mid = a+1 if split=="one" else (a+b)//2
        a,b,c = groups[j]
        counts = list(range(max(0,c-b+mid),min(c,mid-a)+1))
        if node is None:
            node = [j,mid]+[None]*len(counts)
        for i,d in enumerate(counts):
            sub = groups[:j]+[(a,mid,d),(mid,b,c-d)]+groups[j+1:]
            node[2+i] = expand(sub,node[2+i])
        return node

    cert["tree"] = expand(groups0,cert["tree"])
    stats = audit(inp,proof,cert,partial=True)
    if checkpoint is not None:
        save(checkpoint,cert)
    return cert,stats,pending


def main():
    ap = ArgumentParser(description=__doc__)
    for key in ("input","product","tree"):
        ap.add_argument(key,type=Path)
    ap.add_argument("--factor",type=Q,default=Q(1))
    ap.add_argument("--budget",type=int,default=3000)
    ap.add_argument("--forward",action="store_true")
    ap.add_argument("--density",type=int,default=2)
    ap.add_argument("--mixes",type=int,default=2)
    ap.add_argument("--split",choices=("half","one","wide"),default="half")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--improved",type=Path)
    args = ap.parse_args()
    inp,proof = load(args.input),load(args.product)
    paths = [f.resolve() for f in (args.input,args.product,args.tree,args.improved) if f is not None]
    insist(len(paths)==len(set(paths)), "use separate paths")
    if args.improved:
        insist(not args.improved.exists(), "use a fresh product path")
    if args.tree.exists():
        insist(args.resume, "use --resume or a fresh tree path")
    old = load(args.tree) if args.resume else None
    cert,stats,pending = explore(inp,proof,args.factor,resume=old,reverse=not args.forward,
                budget=args.budget,density=args.density,mixes=args.mixes,split=args.split)
    save(args.tree,cert)
    print(stats)
    if args.improved:
        new = better_allocation(inp,proof,pending)
        save(args.improved,new)
        print("changed",new["choice"]!=proof["choice"],"start a fresh tree for a new selection")


if __name__ == "__main__":
    main()
