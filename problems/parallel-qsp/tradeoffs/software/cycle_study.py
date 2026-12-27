"""Certified examples of cyclic transfers. Use --generate to make new records."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, permutations, product as cartesian
from math import prod, factorial
from pathlib import Path
import json

from check import insist, verify, load, all_splits
from poly import product, power, save, norm
from negative import reject
from compact import group, filters
from cycles import extend, certificate, transfer, best_cycle
from cycle_check import audit, minimum, UNIT, SCALE
from cells import check_selected_filters
from check import polynomial, root_list
from instances import cases
from report import BASE, decimal, as_csv, shots, LOG40

ROOT = BASE.parent/"cycles"


def write_once(path,data):
    if not path.exists():
        save(path,data)
    insist(load(path)==json.loads(json.dumps(data,default=str)),"existing record differs")


def quadratic():
    # Each real root appears twice in the squared response.
    z=[80,100,125,-71,-85,-116]
    p=power(product([[-Q(u,128),Q(1)] for u in z]),2)
    layers=[dict(f=[-u,128],multiplicity=2,precision=7,upper=[[u,0,0]]) for u in z]
    inp=dict(k=3,q=2,coefficients=p,error=0)
    rows=[[0,5],[1,4],[2,3]]
    pts=root_list(p,layers)
    norms={}
    bounds={}
    for row in rows:
        label=",".join(map(str,row))
        _,bounds[tuple(row)],norms[label]=group(pts,row,32)
    witness=norm(p,32)[2:]
    proof=dict(kind="product",variant="exact",polynomial=p,bins={"initial":rows},
               choice="initial",norms=norms,roots=layers,bias=[0,"0"],target_norm=witness,
               response_norm=witness,exhaustive=False,
               compiled=filters(p,pts,rows,lambda r:bounds[tuple(r)]))
    verify(inp,proof)
    return inp,proof


def exact_pairing(old,new):
    # Endpoint values and the one stationary value give exact amplitudes.
    z=[Q(i,128) for i in [80,100,125,-71,-85,-116]]

    def pair(row):
        a,b=sorted(z[i] for i in row)
        return max(abs((1-a)*(1-b)),abs((1+a)*(1+b)),(a-b)**2/4)

    def price(groups):
        return prod(map(pair,groups))
    start=old["bins"][old["choice"]]
    final=new["bins"][new["choice"]]
    costs=[price(g) for g in all_splits(6,3,2)]
    baseline=price(start)
    near=[]
    for i,j in combinations(range(3),2):
        for u,v in cartesian(start[i],start[j]):
            near.append(price(transfer(start,[(i,[u]),(j,[v])])))
    insist(len(costs)==15 and len(near)==12 and min(near)>baseline>min(costs)
           and min(costs)==price(final) and costs.count(min(costs))==1,"pairing example")
    return baseline,min(near),min(costs)


def recurrence_tests():
    # Compare both directions of the path DP with brute-force enumeration.
    count=0
    for k,w in [(2,2),(3,3),(4,2),(5,2)]:
        nodes=[list(range(j*w,(j+1)*w)) for j in range(k)]
        ids=[(j,(i,)) for j,r in enumerate(nodes) for i in r]
        for seed in range(3):
            prices=[5+(3*i+seed)%11 for i in range(k)]
            graph=[[None if i//w==j//w else 3+(i*17+j*13+i*j+3*seed)%20
                    for j in range(w*k)] for i in range(w*k)]
            arcs=[[x*UNIT//prices[j//w] if x is not None else None
                   for j,x in enumerate(row)] for row in graph]
            a=b=Q(1)
            for length in range(2,k+1):
                for chosen in permutations(range(k),length):
                    if chosen[0]!=min(chosen):
                        continue
                    denom=prod(prices[i] for i in chosen)
                    for path in cartesian(*(nodes[j] for j in chosen)):
                        def score(m):
                            return prod(m[path[i-1]][j] for i,j in enumerate(path))
                        a=min(a,Q(score(graph),denom))
                        b=min(b,Q(score(arcs),UNIT**length))
                        count+=1
                val,cycle=best_cycle(prices,nodes,ids,graph,length)
                insist(val==a and minimum(nodes,arcs,length)==b,"directed DP")
                if cycle:
                    seq=[ids.index(c) for c in cycle]
                    insist(len(set(i for i,_ in cycle))==len(cycle)
                           and Q(prod(graph[seq[i-1]][v] for i,v in enumerate(seq)),
                                 prod(prices[t] for t,_ in cycle))==a,"path readback")
    print("Brute-force paths",count,flush=True)


def mutation_tests(inp,old,new,cert):
    def test(edit,reason):
        c=deepcopy(cert)
        edit(c)
        reject(lambda:audit(inp,new,c),reason)
    test(lambda c:c["lower"].__setitem__(0,"2"),"incorrect cycle lower bound")
    test(lambda c:c["probes"][0].pop(),"wrong number of arc witnesses")
    test(lambda c:c["probes"][0].__setitem__(0,SCALE+1),"invalid probe")
    test(lambda c:c["sizes"].append(1),"neighborhood shape")
    reject(lambda:audit(inp,old,cert),"wrong incumbent rows")
    stale=dict(new,compiled=old["compiled"])
    reject(lambda:extend(inp,stale),"stale cell implementation")
    same,record=extend(inp,new,length=3)
    insist(same==new and not record,"cycle restart")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--generate",action="store_true")
    ap.add_argument("--root",type=Path,default=ROOT)
    ap.add_argument("--results",type=Path,default=BASE)
    args=ap.parse_args()
    if args.generate:
        args.root.mkdir(parents=True,exist_ok=True)
    recurrence_tests()
    examples=cases()
    rows=[]
    pairs=[("three-pairs","exact"),("entropy-3-2","exact"),("complex-3-3","mesh"),
           ("entropy-3-8","exact"),("entropy-3-8","carrier"),("entropy-3-8","mesh"),
           ("edge-4-8","carrier"),("edge-4-8","mesh")]
    insist(sum(LOG40**i/factorial(i) for i in range(24))>40,"logarithm")
    for case,mode in pairs:
        path=args.root/(case+"-"+mode+".json")
        check=path.with_suffix(".check.json")
        if case=="three-pairs":
            inp,old=quadratic()
            if args.generate:
                write_once(args.root/"input.json",inp)
                write_once(args.root/"initial.json",old)
            insist(load(args.root/"input.json")==json.loads(json.dumps(inp,default=str))
                   and load(args.root/"initial.json")==json.loads(json.dumps(old,default=str)),
                   "three-pair inputs")
            inp,old=load(args.root/"input.json"),load(args.root/"initial.json")
        else:
            inp=load(args.results/case/"input.json")
            old=load(args.results/case/(mode+".json"))
            insist(inp==json.loads(json.dumps(examples[case][0],default=str)),"input drift")
        sizes=[1,2] if inp["q"]>=4 else [1]
        if args.generate:
            if not path.exists():
                proposed,_=extend(inp,old,sizes,3,12,5,28)
                write_once(path,proposed)
            if not check.exists():
                write_once(check,certificate(inp,load(path),sizes,3,12))
        new=load(path)
        cert=load(check)
        insist(new["polynomial"]==old["polynomial"] and new["roots"]==old["roots"]
               and new["variant"]==old["variant"]==mode and cert["length"]==3
               and cert["sizes"]==sizes and all(new["bins"].get(k)==rows
               for k,rows in old["bins"].items()),"wrong parent, responses or move set")
        before=verify(inp,old)
        after,lower=audit(inp,new,cert)
        insist(after["amplitude"][1]<=before["amplitude"][1],"changed upper bound")
        if new["choice"]!=old["choice"]:
            f=polynomial(new["polynomial"])
            check_selected_filters(f,root_list(f,new["roots"]),new)
        if case=="three-pairs":
            trial,steps=extend(inp,old,sizes,3,12,5,28)
            insist(trial["bins"]==new["bins"] and len(steps)==1 and len(steps[0][1])==3,
                   "three-way move")
            x,y,z=exact_pairing(old,new)
            print("Three pairs before / best swap / optimum",x,y,z,flush=True)
            mutation_tests(inp,old,new,cert)
        if (case,mode)==("entropy-3-8","mesh"):
            trial,steps=extend(inp,old,[1,2],3,12,5,28)
            insist(len(steps)==1 and steps[0][0]<1 and
                   steps[0][1]==[(0,(11,12)),(1,(10,13))] and
                   trial["bins"][trial["choice"]]==new["bins"][new["choice"]]
                   and transfer(old["bins"][old["choice"]],steps[0][1])==
                   new["bins"][new["choice"]],"entropy transfer history")
        app=examples[case][3] if case in examples else Q(0)

        def budget(result):
            return shots(result["implemented"],result["bias"]+result["rounding"]+app)
        record=dict(case=case,mode=mode,k=inp["k"],q=inp["q"],
                    before_lo=decimal(before["amplitude"][0],lower=True),
                    before_hi=decimal(before["amplitude"][1]),
                    after_lo=decimal(after["amplitude"][0],lower=True),
                    after_hi=decimal(after["amplitude"][1]),
                    changed=after["amplitude"][1]<before["amplitude"][0],
                    used=decimal(after["implemented"]),before_shots=budget(before),
                    after_shots=budget(after),one=decimal(lower[0],lower=True),
                    two=decimal(lower[1],lower=True) if len(lower)>1 else "",
                    no_improvement=min(lower)==1)
        print(case,mode,record["changed"],record["one"],record["two"],flush=True)
        rows.append(record)
    payload=as_csv(rows).encode()
    dest=args.root/"study.csv"
    if args.generate and not dest.exists():
        dest.write_bytes(payload)
    insist(dest.read_bytes()==payload,"changed local bounds")
    print("Replayed",len(rows),"strict improvements",sum(r["changed"] for r in rows),
          "certified neighborhoods",sum(r["no_improvement"] for r in rows))


if __name__=="__main__":
    main()
