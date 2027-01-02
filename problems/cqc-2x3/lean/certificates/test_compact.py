"""Check the exact text and dependencies of grouping on real leaves."""
from pathlib import Path
import re
import sys
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from record_replay import require
from compact_disk import compact,decompose
import typed_frontier as tf
import mixed_disk as m


def test(i,entry):
    original=list(m.individual(i,entry))
    groups=list(compact(i,original,limit=42 if i in m.CLUSTERS else 14))
    if i in m.CLUSTERS:
        from disk_schedule import plan
        plan(i,groups)
        require(groups==list(m.generate(i,entry)),"production schedule")
    require(1<len(groups)<len(original),"ineffective grouping")
    def bodies(items):
        return "".join(decompose(s)[1] for n,s in items)
    require(bodies(groups)==bodies(original),"theorem text changed")
    expected=dict(groups)
    require(len(expected)==len(groups) and groups[-1][0]==f"ProofDisk{i:04d}",i)
    seen=set()
    reports=[]
    for name,text in groups:
        deps,_,checks=decompose(text)
        require(set(d for d in deps if d.startswith("Proof"))<=seen,"invalid import")
        require(not set(checks).intersection(reports),"repeated report")
        reports+=checks
        seen.add(name)
    damaged=original[:-1]
    try:
        list(compact(i,damaged))
    except (RuntimeError,ValueError):
        pass
    else:
        raise ValueError("missing endpoint accepted")
    print("IDENTICAL",i,len(original),"files to",len(groups),"reports",len(reports),flush=True)


if __name__=="__main__":
    from matrix_archive import load
    records={k:r for g in load().values() for k,r in g["entries"].items() if k.startswith("rB")}
    pairs=tf.decoded()
    ids=json.load(open(HERE/"batches/prices.json"))["addresses"]
    require(ids==[560,587],"fixed data")
    if sys.argv[1:]==["--cluster"]:
        ids=json.loads((HERE/"batches/cluster.json").read_bytes())["addresses"]
        require(ids==[611,856],"fixed disk examples")
    for i in ids:
        tag,ds=pairs[i]
        label="r"+tag
        test(i,(label,records[label],ds[1][1],ds[0][1]))
