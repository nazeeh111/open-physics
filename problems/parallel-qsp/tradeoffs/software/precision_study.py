"""Gaussian response design and reproducible, rational replay at two caps."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from check import insist, load
from negative import reject
from precision_check import audit
from report import as_csv, decimal

SIZES = (12,24,36)
SHIFT = ("1","3/2","2","3")
CUTS = ((2,"0"),(2,"3/2"),(4,"0"),(4,"3/2"))


def make(m,mode,l,a):
    from check import center_data, root_list
    from poly import T, evaluate, from_cheb, norm, scale, sub, to_cheb
    from roots import isolate
    from row_prices import propose
    a = Q(a)
    n = m-l
    c = to_cheb([Q((-1)**(j//2),factorial(j//2)) if j%2==0 else Q(0)
                 for j in range(4*m+9)])
    if mode=="shift":
        c[2*m] += abs(c[2*m+2])*(a**m-1)
        core = from_cheb(c[:2*m+1])
    else:
        # Reduce the Taylor sum modulo T_{2n+2} then repeatedly divide
        # by 1-u*x^2 there. Each division adjusts one multiple of T.
        for j in range(len(c)-1,2*n+2,-1):
            c[abs(4*n+4-j)] -= c[j]
        core = from_cheb(c[:2*n+1])
        u = a*a/m
        if u:
            v = T(2*n+2)[::2]
            t = evaluate(v,1/u)
            for _ in range(l):
                w = evaluate(core[::2],1/u)/t
                f = sub(core[::2],scale(v,w))
                z = [f[0]]
                for x in f[1:]:
                    z.append(x+u*z[-1])
                insist(z.pop()==0,"failed rational division")
                core = [z[j//2] if j%2==0 else Q(0) for j in range(2*n+1)]
    roots = isolate(core,100)
    pts = root_list(core,roots)
    proof = dict(roots=roots,scale=core[-1]/roots[0]["f"][-1])
    if mode=="shift":
        insist(all(pts[m-1-i]==(-x,y,r) for i,(x,y,r) in enumerate(pts)),
               "root proposal lost reflection")
        def ratio(i):
            x,y,_ = pts[i]
            return ((abs(x)+1)**2+y*y)/((abs(x)-1)**2+y*y)
        s = m//6
        key = sorted(range(3*s),key=ratio,reverse=True)
        groups = []
        for j in range(s):
            group = [m-1-key[s-j-1],key[s+j],key[3*s-j-1]]
            groups.extend([group,[m-1-i for i in group]])
        peaks = [norm(center_data(pts,g)[0],55)[2:] for g in groups]
        proof.update(bins=groups,peaks=peaks,dual=propose(pts,groups,peaks))
    return proof


def tests(m,mode,l,a,proof):
    def test(reason,change):
        changed = deepcopy(proof)
        change(changed)
        reject(lambda:audit(m,mode,l,a,changed),reason)
    if mode=="shift":
        p = proof["dual"]
        test("wrong projection",lambda b:b.update(scale=2*Q(proof["scale"])))
        test("alternative price",lambda b:b["dual"]["prices"].__setitem__(0,1<<400))
        test("selected row underpriced",lambda b:b["dual"]["prices"].__setitem__(0,1))
        test("alternative price",lambda b:b["dual"].update(probes=[]))
        test("bad probe",lambda b:b["dual"].update(probes=p["probes"]*2))
        test("bad integer",lambda b:b["bins"][0].__setitem__(0,False))
        test("full bins",lambda b:b["bins"][0].__setitem__(0,b["bins"][1][0]))
    else:
        test("interpolation residual",lambda b:b.update(scale=2*Q(proof["scale"])))
        reject(lambda:audit(m,mode,l,"7/4",proof),"interpolation residual")


def power_bound(x,lower):
    """Scientific notation at one significant digit, directed outwards."""
    e = 0
    while x<1:
        e -= 1
        x *= 10
    j = x//1 if lower else -((-x)//1)
    return "1e"+str(e+1) if j==10 else str(j)+"e"+str(e)


def run(root,generate=False):
    if generate:
        root.mkdir(parents=True,exist_ok=True)
    recipes = [("shift",0,a) for a in SHIFT]+[("interpolate",l,a) for l,a in CUTS]
    rows = []
    for m in SIZES:
        for mode,l,a in recipes:
            name = f"{m}-{mode}-{l}-{a.replace('/','_')}"
            path = root/(name+".json")
            if generate and not path.exists():
                from poly import save
                proposal = make(m,mode,l,a)
                audit(m,mode,l,a,proposal)
                save(path,proposal)
            proof = load(path)
            low,high,(ci,cs),triple = audit(m,mode,l,a,proof)
            if m==12 and (mode,l,a) in (("shift",0,"1"),("interpolate",2,"3/2")):
                tests(m,mode,l,a,proof)
            row = dict(m=m,method=mode,l=l,parameter=a,
                       error_lower=power_bound(low,True),error_upper=power_bound(high,False),
                       interval_lower=decimal(ci[0],lower=True),interval_upper=decimal(ci[1]),
                       squares_lower=decimal(cs[0],lower=True),squares_upper=decimal(cs[1]))
            if triple:
                (u,v),(x,y),price = triple
                row.update(cubic_lower=decimal(u,lower=True),cubic_upper=decimal(v),
                           endpoint_lower=decimal(x,lower=True),endpoint_upper=decimal(y),
                           rows=price["rows"])
            rows.append(row)
            print(name,row["error_upper"],row["interval_upper"],
                  row.get("cubic_upper",""),flush=True)
    path = root/"study.csv"
    table = as_csv(rows)
    if generate and not path.exists():
        path.write_text(table)
    insist(path.read_text()==table,"Gaussian error table drift")
    print("Verified",len(rows),"responses and",sum("rows" in row for row in rows),
          "strict cubic certificates")


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,
                        default=Path(__file__).resolve().parents[1]/"counts"/"precision")
    parser.add_argument("--generate",action="store_true")
    args = parser.parse_args()
    run(args.root,args.generate)
