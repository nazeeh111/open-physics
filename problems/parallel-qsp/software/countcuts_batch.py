"""Replay compressed two-thread proofs and compare with the older type enumeration."""
from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from itertools import product
from math import comb
from pathlib import Path

from countcuts_check import binary_log, verify
from profiles_check import parse
from edge_batch import SIX, edge
from profile_batch import CASES
from verify import read, require

BASE = Path(__file__).resolve().parents[1]
GAP = 72
BANDS = (3,21,1001,10**6+1,10**9+1,10**18+1)


def cases():
    for name,k,types in CASES:
        if k==2:
            yield name, types, BASE/"profiles"/(name+".json")
    yield "six", SIX, BASE/"reserves"/"six-check.json"
    for n in (64,511,1024):
        yield f"edge-{n}", edge(n), BASE/"reserves"/f"edge-{n}.json"
    for n in BANDS:
        yield f"band-{n}", [[-1,0,n],[1,0,n],[0,0,n]], None
    yield "unequal", [[-1,0,10**9+1],[1,0,10**9+3]], None


def columns(types):
    """Inclusion-exclusion for the number of feasible first columns."""
    m = [v for a,h,v in types]
    d = sum(m)//2
    r = len(m)
    return sum((-1)**sum(mask)*comb(t+r-1,r-1)
               for mask in product(range(2),repeat=r)
               if (t:=d-sum(b*(j+1) for b,j in zip(mask,m)))>=0)


def overlap(old,ans):
    """Certify log2(old_lo) <= new_hi and new_lo <= log2(old_hi)."""
    p = ans["precision"]+64
    def logs(t):
        l = binary_log(t,p)
        return (l,l) if t & (t-1)==0 else (l,l+2)
    def interval(q):
        a,b = logs(q.numerator)
        c,d = logs(q.denominator)
        return a-d,b-c
    a,b = old
    u,v = ans["log2_squared"]
    return interval(a)[1] <= v << 64 and u << 64 <= interval(b)[0]


def original(source,types):
    data = read(source)
    require(parse(data)==parse(types),"modified type list")
    return data


def comparison(old,types,ans):
    # The earlier verifier encloses the actual cost in ordinary rationals.
    from profiles_check import check
    prev = read(old)
    outcome = check(prev,types,2,prev["gap"])
    require(outcome["exact"],"old optimum unresolved")
    require(overlap(outcome["squared"],ans),"old interval overlap unproved")
    return outcome["bins"]


def run_batch(folder,build=False):
    if build:
        from countcuts import run,start
        from solve import save
        folder.mkdir(parents=True,exist_ok=True)
    rows = []
    for name,types,old in cases():
        source = folder/(name+".types.json")
        proof = folder/(name+".json")
        if build and not source.exists():
            save(types,source)
        types = original(source,types)
        if build:
            doc = read(proof) if proof.exists() else start(types,GAP)
            state = verify(doc,types,GAP)
            if state["frontier"]:
                run(doc,types,GAP,-1,proof)
        doc = read(proof)
        ans = verify(doc,types,GAP,True,True)
        prior = comparison(old,types,ans) if old else ""
        lo,hi = ans["log2_squared"]
        bins = columns(types)
        if name.startswith("band-"):
            j = types[0][2]//2
            require(doc["best"]==[j,j,j+1],"band filter optimum")
            require(bins==3*(j+1)**2,"band size count")
        d = sum(row[2] for row in types)
        cuts = [step for step in doc["actions"] if step[0]=="cut"]
        row = dict(case=name,D=d,types=len(types),first_columns=bins,old_samples=prior,
                   steps=ans["actions"],cuts=len(cuts),reflected=sum(step[-1] for step in cuts),
                   leaves=doc["actions"].count(["leaf"]),proof_bytes=proof.stat().st_size,
                   log2_K2_lo=lo,log2_K2_hi=hi,denom_power=ans["precision"])
        print(name,bins,"columns",row["steps"],"steps",row["proof_bytes"],"bytes",flush=True)
        rows.append(row)
    buf = StringIO()
    tab = DictWriter(buf,list(rows[0]),lineterminator="\n")
    tab.writeheader()
    tab.writerows(rows)
    path = folder/"proofs.csv"
    if build:
        path.write_bytes(buf.getvalue().encode())
    require(path.read_bytes()==buf.getvalue().encode(),"table mismatch")


if __name__=="__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder",type=Path,nargs="?",default=BASE/"countcuts")
    a.add_argument("--build",action="store_true")
    args = a.parse_args()
    run_batch(args.folder,args.build)
