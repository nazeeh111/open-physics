#!/usr/bin/env python3
"""Cross-check the tables and reproduce the comparisons in the second paper.

Run after replaying the individual files. This does not certify inputs by itself.
"""
from argparse import ArgumentParser
import csv
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from verify import require


def load(root, table):
    with (root/(table+".csv")).open(encoding="utf8", newline="") as f:
        rows=list(csv.DictReader(f))
    data={a["case"]:a for a in rows}
    require(rows and len(data)==len(rows),"empty or repeated case")
    return data


def assess(root):
    search=load(root,"search")
    costs=load(root,"resources")
    joint=load(root,"coupled")
    gates=load(root,"gates")
    extra=load(root,"refined")
    require(set(costs)==set(joint)==set(gates) and len(costs)==18 and
            set(costs)<set(search) and len(search)==34,"case mismatch")
    uncertain={k for k,r in search.items() if r["exact"]=="False"}
    require(set(extra)==uncertain,"missing additional proof")
    ordinary=[r for r in search.values() if r["dfs_nodes"]]
    require(len(ordinary)==30,"reference count")
    for k,r in search.items():
        n=int(r["degree"])//2
        require(int(r["partitions"])==comb(n,n//2)//(1 if n%2 else 2),"partition count")
        require(1<=Q(r["K2_lo"])<=Q(r["K2_hi"])<=Q(r["K2_lo"])*Q("1.00000006"),
                "reported search width")
        if k in extra:
            require(Q(extra[k]["K2_lo"])<=Q(r["K2_hi"]) and
                    Q(extra[k]["K2_hi"])>=Q(r["K2_lo"]),"refined interval disjoint")
    print("initial exact",len(search)-len(uncertain),"additional",len(extra))
    print("pairs",sum(int(r["cuts"]) for r in search.values()))
    for col in ("cuts","dfs_distinct_cuts","dfs_nodes","proof_bytes","dfs_bytes"):
        print("matched",col,sum(int(r[col]) for r in ordinary))
    wins={name:[] for name in ("cap_A","wide_A","serial_A","joint_A","joint_W","wide_W")}
    mixed=[]
    dose=[]
    for k,r in costs.items():
        j,g=joint[k],gates[k]
        h,q,n=int(r["direct_depth"]),int(r["direct_per_run"]),int(r["degree"])//2
        m=(n+1)//2
        require(int(j["cap"])==int(r["degree_cap"])==m and
                int(r["serial_depth"])==2*n+1 and h in (m,2*m),"cap")
        require((int(g["peak"]),int(g["queries"]),int(g["rotations"]))==(h,q,q+2),
                "gate depth")
        require(Q(g["total_bias"])>=Q(r["bias_bound"]) and
                Q(g["approximation"])==Q(r["bias_bound"]) and
                Q(g["implementation_error"])<=Q(1,10**10),"error table")
        require(r["direct_runs"]==g["runs"] and
                int(g["copies"])==2*int(g["runs"]) and
                int(g["total_queries"])==q*int(g["runs"]),"resources")
        if h>m:
            mixed.append(k)
        require(int(j["words"])==int(r["cap_words"]) and
                int(j["orders"])==(m+1)//2,"dictionary size")
        for obj in ("A","W"):
            require(Q(j["full_"+obj+"_lo"])<=Q(j[obj+"_hi"]),"interpolation")
        for method,keys in wins.items():
            family,obj=method.split("_")
            l,u=Q(r["direct_"+obj+"_lo"]),Q(r["direct_"+obj+"_hi"])
            if family=="joint":
                lo,hi=Q(j[obj+"_lo"]),Q(j[obj+"_hi"])
            else:
                lo,hi=Q(r[method+"_lo"]),Q(r[method+"_hi"])
            require(0<l<=u and 0<lo<=hi and (u<lo or l>hi),"overlap "+k+" "+method)
            if u<lo:
                keys.append(k)
        require(int(g["runs"])<int(r["appendix_runs"]),"Appendix comparison")
        if int(g["runs"])<int(r["reflection_runs"]):
            dose.append(k)
    print("mixed-parity allocations charged twice",len(mixed),mixed)
    print("against reflection",len(dose))
    for k,v in wins.items():
        print("smaller direct",k,len(v),v)
    print("largest uniform implementation error",
          max(Q(g["implementation_error"]) for g in gates.values()))
    return wins


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    assess(ap.parse_args().folder)
