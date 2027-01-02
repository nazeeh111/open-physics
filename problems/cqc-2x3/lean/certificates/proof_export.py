"""Export the proof closure of a selected range for reuse in a compatible Lean 4.19 build.

Every file must match both the source ledger and a restored immutable cache.
No project dependencies, credentials or working files are included.
"""
from pathlib import Path
import argparse
from hashlib import sha256
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from row_snapshot import inspect, digest, check


def closure(data, ids, sides=("Matrix","Disk")):
    picked={}
    def visit(n):
        if n in picked:
            return
        entry=data["proofs"][n]
        for dep in re.findall(r"^import CQC\.(\w+)$",entry["source"], re.M):
            if dep.startswith("Proof"):
                visit(dep)
            else:
                check(dep in ("RowIntervals","RowParts","ActiveMatrix","SplitBlocks","ParsedDisk","ReadChunks",
                              "SeriesCheckpoint","SingleTail","ContactCheckpoint","ProbeSplit","MovingKeys","TailPlan",
                              "FastTrials","GainCheckpoint","ContactPath","Visit","BlockAssembly","LaneMotion","JetTriangle","LaneCost","LaneEntry","SchurPass"), dep)
        picked[n]=entry["artifact"]
    for i in ids:
        for name in sides:
            visit(f"Proof{name}{i:04d}")
    return picked


def key(data, saved):
    proof=closure(data,saved)
    check(all(re.fullmatch("[0-9a-f]{64}", x) for x in proof.values()),"object digests")
    return json.dumps(dict(ids=saved,objects=proof),sort_keys=True,indent=1)+"\n"


def verify(data,saved,folder):
    state=key(data,saved)
    check((folder/"manifest.json").read_text()==state,"manifest")
    proof=json.loads(state)["objects"]
    checks={p.name:digest(p) for p in folder.iterdir() if p.name!="manifest.json"
            and p.is_file() and not p.is_symlink()}
    check(checks=={n+".olean":s for n,s in proof.items()},"file set or content")
    check(len(list(folder.iterdir()))==len(proof)+1,"extra object")
    print("Checked",len(proof),"objects for",len(saved),"paired addresses")
    print("Manifest",sha256(state.encode()).hexdigest())


def export(data, saved, base, dest):
    dest.mkdir()
    state=key(data,saved)
    manifest=json.loads(state)
    for n,s in manifest["objects"].items():
        p=base/"CQC"/(n+".olean")
        check(p.is_file() and digest(p)==s,n)
        with (dest/p.name).open("xb") as stream:
            stream.write(p.read_bytes())
    with (dest/"manifest.json").open("x") as stream:
        stream.write(state)
    verify(data,saved,dest)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument("--export",type=Path,nargs=2)
    group.add_argument("--verify",type=Path)
    args=p.parse_args()
    data,saved=inspect()
    if args.export:
        export(data,saved,*args.export)
    else:
        verify(data,saved,args.verify)
