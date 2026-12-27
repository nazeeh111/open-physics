"""Compare complete count trees and check their lower prices independently."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

from check import insist, load, verify, root_list, polynomial
from cells_study import restore
from count_check import audit, BITS, GRID, bound_column, lower_log
from negative import reject
from report import as_csv, decimal, BASE
from poly import save

CASES = [("complex-2-4","exact"),("complex-2-4","mesh"),("edge-2-4","mesh"),
         ("wave-2-4","exact"),("thermal-2-10","carrier"),("thermal-2-10","mesh"),
         ("width-2-12","exact")]


def fixture(case, mode):
    src = BASE/case
    inp = load(src/"input.json")
    proof = load(src/(mode+".json"))
    if (case,mode)==("thermal-2-10","mesh"):
        proof = restore(proof,load(BASE.parent/"cells"/"thermal-2-10-mesh.json"))
    return inp,proof


def log_checks():
    # Independent bounds from atanh on [1,2]. The omitted tail is
    # at most 3/3**81. No floating logs enter this comparison.
    def series(x):
        v = (x-1)/(x+1)
        return 2*sum(v**j/j for j in range(1,81,2))
    l2 = series(Q(2))
    err = Q(3,3**81)
    total = 0
    for a in (1,2,3,5,7,11,31,127,2**54-1,2**80+1):
        for b in (1,3,5,11,16,33,131071,2**64+1):
            x=Q(a,b)
            d=0
            while x<1:
                x*=2
                d-=1
            while x>=2:
                x/=2
                d+=1
            y=series(x)
            low=d+y/(l2+err)
            top=d+(y+err)/l2
            for shift in (-160,0,153):
                tick=lower_log(a<<max(0,shift),b<<max(0,-shift))
                insist(Q(tick,1<<BITS)<=low+shift and top+shift<=Q(tick+2,1<<BITS),
                       "directed log approximation")
                total+=1
    return total


def negative_tests(inp,proof,cert):
    def bad(node,why):
        reject(lambda: audit(inp,proof,node),why)
    bad(dict(cert,order=[0]*len(cert["order"])), "index permutation")
    bad(dict(cert,tree=None),"incomplete")
    bad(dict(cert,tree=0),"nonterminal")
    bad(dict(cert,tree=-1),"unresolved terminal")
    reject(lambda:audit(inp,proof,dict(cert,tree=-1),True),"unresolved terminal")
    bad(dict(cert,factor="1/2"),"invalid factor")
    bad(dict(cert,tree=["test",GRID+1,0,1]),"probe outside")
    bad(dict(cert,tree=["test",True,0,1]),"probe outside")
    bad(dict(cert,tree=["test",0,0,0]),"bad integer")
    bad(dict(cert,tree=["test",0,0,1]),"insufficient price")
    bad(dict(cert,tree=["test",0,0]),"price mixture")
    bad(dict(cert,tree=[0,1,None,None]),"invalid count split")
    bad(dict(cert,tree=[1,3,None,None]),"incomplete count branches")
    bad(dict(cert,tree=[1,3,None,None,None,None]),"incomplete count branches")
    bad(dict(cert,tree=["except",0,0,1]),"invalid minimizing exception")
    bad(dict(cert,tree=[999,3,0,0]),"bad group index")
    partial=audit(inp,proof,dict(cert,tree=[1,3,None,None,None]),True)
    insist(partial["ratio_sq"] is None and partial["pending"]==35,"partial coverage")
    # The runner-up estimate must pay for the second allocation too.
    p=deepcopy(cert)
    p["tree"]=["except",0,0,1]
    pair=proof["bins"][proof["choice"]]
    p["order"]=pair[0]+pair[1]
    bad(p,"insufficient price")
    insist(audit(inp,proof,cert)["ratio_sq"]==1,"control rejected")


def terminal_groups(points,order,node,groups):
    """Explicitly reconstruct covered labels on small instances."""
    if node==0 or node[0] in ("test","except"):
        from itertools import product as cross
        choices=[list(combinations(range(a,b),c)) for a,b,c in groups]
        leaves=[tuple(sorted(v for piece in parts for v in piece)) for parts in cross(*choices)]
        if node!=0:
            columns=bound_column([points[i] for i in order])
            vals=[]
            for ids in leaves:
                total=0
                for x,y,w in zip(node[1::3],node[2::3],node[3::3]):
                    total+=w*sum(columns(x if i in ids else y)[i] for i in range(len(points)))
                vals.append(total)
            vals.sort()
            yield node,leaves,vals[int(node[0]=="except")]
        else:
            yield node,leaves,None
        return
    j,mid=node[:2]
    a,b,c=groups[j]
    for child,d in zip(node[2:],range(max(0,c-b+mid),min(c,mid-a)+1)):
        yield from terminal_groups(points,order,child,
                       groups[:j]+[(a,mid,d),(mid,b,c-d)]+groups[j+1:])


def direct_cross_check(proof,cert,report):
    from count_check import target_tick
    p=polynomial(proof["polynomial"])
    pts=root_list(p,proof["roots"])
    cutoff=target_tick(report,p[-1],Q(1))
    seen=[]
    for cut,covered,price in terminal_groups(pts,cert["order"],cert["tree"],[(0,1,1),(1,8,3)]):
        seen.extend(covered)
        if cut!=0:
            insist(price>=cutoff*sum(cut[3::3]), "explicit price fails")
    insist(sorted(seen)==[(0,)+b for b in combinations(range(1,8),3)],"lost split")
    insist(report.get("optimal") is True,"no small optimum")


def repeated_and_loose(history):
    from check import individual, multiply
    from compact import filters
    def make(layers,pair):
        p = [1]
        for layer in layers:
            for _ in range(layer["multiplicity"]):
                p = multiply(p,layer["f"])
        p = [Q(x,p[-1]) for x in p]
        inp = dict(k=2,q=2,coefficients=p)
        pts = root_list(p,layers)
        cert = dict(kind="product",variant="exact",polynomial=p,exhaustive=False,
              bias=[0,"0"],target_norm=[1,"0"],response_norm=[1,"0"],
              roots=layers,bins={"start":pair},choice="start",
              norms={",".join(map(str,row)):[1,"0"] for row in pair},
              compiled=filters(p,pts,pair,lambda r:individual(pts,r,[1,"0"])[1]))
        verify(inp,cert)
        return inp,cert

    rep = make([dict(f=[4,0,1],multiplicity=4,precision=1,upper=[[0,4,0]])],
               [[0,1],[2,3]])
    tree = dict(order=list(range(4)),tree=0,factor="1")
    for proof in (tree,dict(tree,tree=[1,2,[2,3,0,0],0])):
        result = audit(*rep,proof)
        insist(result["selected"]==3 and result["ratio_sq"]==1,"repeated copies")
    loose = make([dict(f=[-x,8],multiplicity=2,precision=3,upper=[[x,0,0]])
                  for x in (-6,-3,3,6)],[[0,3],[1,2]])
    reject(lambda:audit(*loose,tree),"nonterminal")
    if history:
        from count_search import explore,better_allocation
        cert,check,pending = explore(*rep,budget=1)
        insist(cert["tree"]==0 and check["selected"]==3 and not pending,"copy symmetry")
        resumed,check,pending = explore(*rep,resume=dict(tree,tree=[1,2,[2,3,-1,0],-1]))
        insist(check["selected"]==3 and not pending,"resume with symmetric copies")
        # The coarse upper bound on the true optimum exceeds the exact cost
        # of a suboptimal rival. Never accept the latter as an improvement.
        bad = [[[0,2],[1,3]]]
        insist(verify(*loose)["amplitude"][1] > Q(1500625,1048576) >
               Q(245025,1048576),"coarse comparison")
        insist(better_allocation(*loose,bad)==loose[1],"true cost worsened")
    print("Repeated copies and overlapping bounds checked",flush=True)


def restart(inp,proof):
    from count_search import explore, better_allocation
    from compact import filters
    from check import individual
    with TemporaryDirectory() as td:
        path=Path(td)/"history.json"
        small,check,_ = explore(inp,proof,budget=1,checkpoint=path)
        insist(check["pending"] and load(path)==small, "first snapshot")
        final,check,_ = explore(inp,proof,resume=load(path),checkpoint=path)
        clean,clean_stat,_ = explore(inp,proof)
        insist(final==clean==load(path) and check==clean_stat and not check["pending"],
               "different resumed proof")
        reject(lambda:explore(inp,proof,resume=dict(final,tree=0)),"nonterminal")
        again,same,_=explore(inp,proof,resume=load(path),budget=0)
        insist(again==final and same==check,"unstable restart")
    # Remove the known alternatives and start with the most expensive one.
    old=deepcopy(proof)
    costs=verify(inp,proof)["alternatives"]
    tag=max(costs,key=lambda name:costs[name][1])
    pair=old["bins"][tag]
    old["bins"]={tag:pair}
    old["choice"]=tag
    old["exhaustive"]=False
    keys=[",".join(map(str,row)) for row in pair]
    old["norms"]={key:old["norms"][key] for key in keys}
    p=polynomial(old["polynomial"])
    pts=root_list(p,old["roots"])
    def upper(row):
        return individual(pts,row,old["norms"][",".join(map(str,row))])[1]
    old["compiled"]=filters(p,pts,pair,upper)
    tree,check,failed=explore(inp,old)
    insist(check["pending"] and failed,"poor allocation certified")
    _,again,prior=explore(inp,old,resume=tree,budget=0)
    insist(again==check and prior==failed and check["unresolved"]==len(failed),
           "dropped previously tried assignments")
    new=better_allocation(inp,old,failed)
    insist(verify(inp,new)["amplitude"][1]<verify(inp,old)["amplitude"][0],
           "no improvement")
    newtree,check,_=explore(inp,new)
    insist(check["ratio_sq"]==1,"new winner not certified")
    print("Restart and improvement from",tag,"to",new["choice"],flush=True)


def run(root,generate,history):
    print("Directed log tests",log_checks(),flush=True)
    repeated_and_loose(history)
    rows=[]
    for case,mode in CASES:
        inp,proof=fixture(case,mode)
        result=verify(inp,proof)
        row=dict(case=case,variant=mode,q=inp["q"],chosen=proof["choice"],
                lo=decimal(result["amplitude"][0],lower=True),hi=decimal(result["amplitude"][1]))
        for variant,split,mix in (("one","one",0),("halfplain","half",0),("half","half",2)):
            path=root/(case+"-"+mode+"-"+variant+".json")
            if generate and not path.exists():
                from count_search import explore
                cert,stats,_=explore(inp,proof,split=split,mixes=mix,budget=5000)
                insist(stats["ratio_sq"]==1,"generation incomplete")
                save(path,cert)
            cert=load(path)
            check=audit(inp,proof,cert)
            insist(check["ratio_sq"]==1 and check["selected"]==1,"missing exact winner")
            if not mix:
                insist(check["mixed"]==0,"unexpected mixed price")
            if inp["q"]==4:
                direct_cross_check(proof,cert,result)
            if variant=="half" and (case,mode)==CASES[0]:
                negative_tests(inp,proof,cert)
                if history:
                    restart(inp,proof)
            if history:
                from count_search import explore
                ref,_,_=explore(inp,proof,split=split,mixes=mix,budget=5000)
                insist(cert==ref,"changed proposal tree")
            row.update(partitions=check["partitions"])
            row[variant+"_nodes"]=check["nodes"]
            row[variant+"_prices"]=check["tests"]
            if mix:
                row["mixed"]=check["mixed"]
        rows.append(row)
        print(case,mode,row["partitions"],row["mixed"],flush=True)
    text=as_csv(rows)
    out=root/"study.csv"
    if generate and not out.exists():
        out.write_text(text)
    insist(text==out.read_text(),"count table changed")
    print("Verified",3*len(rows),"complete trees on",len(rows),"products")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=BASE.parent/"counts"/"trees")
    p.add_argument("--generate",action="store_true")
    p.add_argument("--history",action="store_true")
    args=p.parse_args()
    if args.generate:
        args.root.mkdir(parents=True,exist_ok=True)
    run(args.root,args.generate,args.history)
