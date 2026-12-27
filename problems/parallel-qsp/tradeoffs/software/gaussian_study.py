"""Rebuild and check the paired-root examples and ideal projector programs."""
import argparse
from math import factorial
from fractions import Fraction as Q
from pathlib import Path

import gaussian
from count_check import audit
from check import load, insist, multiply, polynomial, root_list, verify
from poly import save
from report import decimal, shots, as_csv
import walk_check


def gaussian_bound(inp, cert):
    # Recompute the error from the certified disks on the exterior real line.
    q = inp["q"]
    points = root_list(polynomial(cert["polynomial"]),cert["roots"])
    insist(len(points)==2*q and all(y==0 and r==0 and abs(x)>1 for x,y,r in points),
           "exact dyadic exterior points required")
    plus = sorted(-1/x for x,_,_ in points if x<0)
    minus = sorted(1/x for x,_,_ in points if x>0)
    insist(plus==minus and len(plus)==len(set(plus))==q, "distinct symmetric slopes")
    insist(sum(plus[:q//2+1])>sum(plus[q//2+1:]), "interior sign")
    return abs(sum(2*x*x for x in plus)-1)+sum(x**4 for x in plus)/(1-max(plus)**2)


def signed_order(pts, q):
    denominator,numerators = gaussian.radii(q)
    expected = [(-Q(u,denominator),0,0) for u in numerators]
    expected += [(Q(u,denominator),0,0) for u in numerators]
    insist(pts==expected, "wrong signed ordering of root objects")


def run(root, generate, degrees):
    rows = []
    for q in degrees:
        folder = root/("gaussian-"+str(q))
        if generate and not (folder/"proof.json").exists():
            gaussian.produce(q,root)
        inp,cert,tree = [load(folder/(key+".json")) for key in ("input","product","proof")]
        model,bins,tail = gaussian.data(q)
        insist(inp["basis"]=="power" and inp["k"]==2 and inp["q"]==q and
               polynomial(inp["coefficients"])==model["coefficients"], "Gaussian fixture")
        insist(cert["variant"]=="exact" and cert["choice"]=="slopes" and
               cert["bins"]["slopes"]==bins and gaussian_bound(inp,cert)==tail,
               "exterior input or bias")
        check = audit(inp,cert,tree)
        insist(check["ratio_sq"]==1 and check["selected"]==1 and
               check["tests"]==q and check["nodes"]==q+1, "incomplete slope certificate")
        p = polynomial(cert["polynomial"])
        pts = root_list(p,cert["roots"])
        signed_order(pts,q)
        if q==7:
            from negative import reject
            perm = pts[:]
            perm[0],perm[11] = perm[11],perm[0]
            reject(lambda:signed_order(perm,q),"wrong signed ordering")
        label = sorted(range(2*q),key=lambda i:pts[i][0])
        insist(cert["bins"]["by-sign"]==[list(range(q)),list(range(q,2*q))] and
               cert["bins"]["stride"]==[sorted(label[i::2]) for i in (0,1)],
               "comparison allocations")
        from cells import check_selected_filters
        check_selected_filters(p,pts,cert)
        test = verify(inp,cert)
        alts = test["alternatives"]
        lo,hi = test["amplitude"]
        insist(test["response_norm"]==(1,1) and hi<alts["stride"][0] and
               hi<alts["by-sign"][0] and hi < lo*(1+Q(1,1<<32)), "scale comparison")
        if q==127:
            insist(Q("1.01586")<alts["stride"][0]<=alts["stride"][1]<Q("1.01588") and
                   alts["by-sign"][0]>10**13 and check["partitions"]>723*10**72,
                   "printed large comparison")
        fn = folder/"walk.json"
        if generate and not fn.exists():
            import walk
            gates = walk.program(inp,cert)
            estimate = walk_check.verify(inp,cert,gates)
            insist(estimate["circuit_bias"] < Q(1,10**8),"walk precision")
            save(fn,gates)
        gates = load(fn)
        estimate = walk_check.verify(inp,cert,gates)
        bias = estimate["total_bias"]
        insist(bias < Q(1,10**12),"walk residual")
        used = test["implemented"]
        depth = estimate["depth"]
        calls = sum(len(cmd["rays"]) for cmd in gates["gates"])
        count = shots(used,tail+bias)
        rows.append(dict(q=q,partitions=check["partitions"],cuts=q,
            K2_lo=decimal(lo,lower=True),K2_hi=decimal(hi),
            stride_hi=decimal(alts["stride"][1]),sign_hi=decimal(alts["by-sign"][1]),
            used=decimal(used),walk_bias=decimal(bias,16),model_bias=decimal(tail),
            depth=depth,calls=calls,shots=count,copies=2*count if count else "",
            queries=calls*count if count else ""))
        print("Gaussian",q,depth,calls,decimal(hi),decimal(tail),count,flush=True)

    # For the same function exp(-x^2), one cubic in x^2 per amplitude.
    poly = [Q(0)]*7
    for j in range(4):
        poly[2*j]=Q((-1)**j,4**j*factorial(j))
    prob = multiply(poly,poly)
    path = root/"taylor.json"
    if generate and not path.exists():
        import walk
        g = walk.synthesize(prob)
        insist(walk_check.compare(prob,g,12)<Q(1,10**9),"Taylor synthesis")
        save(path,g)
    g = load(path)
    err = 2*walk_check.compare(prob,g,12)
    insist(err<Q(1,10**12),"Taylor implementation")
    tail = Q(4,4**4*factorial(4))
    d = len(g["rays"])
    count = shots(Q(1),tail+err)
    rows.append(dict(q="Taylor",used="1",walk_bias=decimal(err,16),
                model_bias=decimal(tail),depth=d,calls=2*d,shots=count,
                copies=2*count,queries=2*d*count))
    print("Taylor",d,count,decimal(tail),decimal(err,16),flush=True)
    return as_csv(rows)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1]/"counts")
    p.add_argument("--generate",action="store_true")
    p.add_argument("--large",action="store_true")
    args = p.parse_args()
    if args.generate:
        args.root.mkdir(exist_ok=True,parents=True)
    text = run(args.root,args.generate,[127] if args.large else [7,15,31,63])
    name = args.root/("large.csv" if args.large else "gaussian.csv")
    if args.generate and not name.exists():
        name.write_text(text)
    insist(text==name.read_text(),"Gaussian results changed")
    print("Verified",name.name)
