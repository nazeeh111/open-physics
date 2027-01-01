"""Recheck the comparison methods on the identical rational inputs."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
import sys
import json

from probe_bench import cost, decimal, table
from probe_check import envelope, inventory, need, price, read, verify
from probe_filters import CENTER, encode, input_for


def command(args):
    p = run([sys.executable,"-BSO",*map(str,args)],text=True,capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stderr[-600:]+"\n"+p.stdout[-600:])
    return p.stdout


def polish(root,source,data,doc,m,optimum,build):
    name = f"window-{m}"
    inp = data/(name+".json")
    out = data/(name+".polish.json")
    job = {"k":2,"q":5*m,"quadratics":doc["types"]}
    factor = root/"tradeoffs/factor/factor.py"
    if build and not inp.exists():
        with inp.open("xb") as f:
            f.write(encode(job))
    need(read(inp)==job,"polish input")
    if build and not out.exists():
        command([factor,"solve",inp,out,"--backend","polish","--bits","32"])
    status = json.loads(command([factor,"verify",inp,out,"--json"]))
    need(status["backend"]=="polish" and status["bits"]==32 and
         status["stage"]==status["stages"]==2 and
         status["comparison"]["baseline"]=="cyclic","unfinished polish")
    z = inventory(doc)
    counts = [v[2] for v in z]
    a,b = read(out)["certificate"]["slots"]
    need(a[0]==b[0]==1 and all(i+j==k for i,j,k in zip(a[1],b[1],counts,strict=True)),
         "polish allocation")
    for k in [a[1],b[1]]:
        need(sum(k)==5*m and k[:2]==[2*m,2*m],"wrong exterior shares")
        envelope(z,k,m,-1,-CENTER,Q(0))
        envelope(z,k,m,Q(0),CENTER,1)
    def peak(v):
        return max(price(z,v,t) for t in [-CENTER,CENTER])
    cp = peak(a[1])*peak(b[1])/peak(counts)
    low,high = map(Q,status["chosen"]["K2"])
    l,h = map(Q,status["comparison"]["chosen"]["K2"])
    need(optimum<cp and low<=cp<=high<l<=h and cost(h)==cost(l),"baseline ordering")
    values = dict(polish_K2_lo=decimal(cp,12),polish_K2_hi=decimal(cp,12,up=True),
                  polish=cost(cp),cyclic_K2_lo=decimal(l,10),cyclic_K2_hi=decimal(h,10,up=True),
                  cyclic=cost(h),polish_bytes=out.stat().st_size)
    if m==7:
        import lift_check, lift_split
        path = data/(name+".lift.json")
        if build:
            rounds = read(path)["rounds"] if path.exists() else 0
            lift_split.run(source,path,bits=28,steps=max(0,8-rounds),resume=path.exists())
        record = read(path)
        cert = lift_check.verify(doc,record)
        need(record["bits"]==28 and record["rounds"]==8 and not cert["optimal"]
             and cert["lo"]<=optimum<=cert["hi"],"count search")
        values.update(cut_K2_lower=decimal(cert["lo"],10),cut_K2_upper=decimal(cert["hi"],10,True),
                      cut_trials=cert["trials"],cut_bytes=path.stat().st_size)
    return values


def compare(root,study,dest,build=False):
    sys.path.insert(0,str(root/"software"))
    import ratio_check
    if build:
        dest.mkdir(parents=True,exist_ok=True)
    results = []
    for m in (7,15,31):
        path = study/f"peak-{m}.json"
        doc = read(path)
        need(doc==input_for(m),"filter input")
        f = path.with_suffix(".proof.json")
        cert = read(f)
        optimum = verify(doc,cert)["squared"]
        # The older endpoint localization test does not apply. Use only
        # its arithmetic, which evaluates endpoints after x = (3/4)t.
        z = [(a/CENTER,h/CENTER**2,k) for a,h,k in inventory(doc)]
        floor,buckets,peak,steps = ratio_check.bounds(z,cert["scores"],200000)
        need(floor==optimum,"two-point arithmetic comparison")
        row = dict(m=m,exact_K2_lo=decimal(optimum,12),exact_K2_hi=decimal(optimum,12,up=True),
                   exact_trials=cost(optimum),bytes=f.stat().st_size,
                   buckets=buckets,states=peak,transitions=steps)
        if m<=15:
            row.update(polish(root,path,dest,doc,m,optimum,build))
        results.append(row)
        print(row,flush=True)
    table(dest/"comparison.csv",results,build)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path,help="the parallel-qsp directory")
    parser.add_argument("study",type=Path,help="folder containing peak inputs and proofs")
    parser.add_argument("destination",type=Path)
    parser.add_argument("--build",action="store_true")
    opt = parser.parse_args()
    compare(opt.root.resolve(),opt.study,opt.destination,opt.build)
