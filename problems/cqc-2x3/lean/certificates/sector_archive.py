"""Check the exact Lean sources and joint proof from the first 327-row run.

The stored reports are source-control evidence. For a proof, typecheck
the emitted files, including the actual numerical decisions on each side.
"""
from pathlib import Path
import argparse
import gzip
from hashlib import sha256
import json
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch as k
import row_snapshot as snap
import proof_export
import sector_replay as previous
from record_replay import require

EXTRA="92b3727514eceac722af300fdd156a80b17a6ad4f0a8228bf6f81463e8324f3c"
JOINT="3a79e60e8d45e083bd8ad0d4f3e924434b431d640c00545f824f17cef3f27737"
INTERVAL="33318e23efa498cec4a3ed049b37764763e12a2f7fe5518ad1651ceab3bd5168"
ARCHIVE=HERE/"sector-327.json.gz"


def digest(s):
    return sha256(s.encode()).hexdigest()


def encode(data):
    return json.dumps(data,sort_keys=True,indent=1)+"\n"


def extension(path):
    out={}
    for line in path.read_text().splitlines():
        v=json.loads(line)
        require(v["name"] not in out,v["name"])
        v["seconds"]=float(v["seconds"])
        out[v["name"]]=v
    require(digest(encode(out))==EXTRA,"different 253-object manifest")
    return out


def frame(data, prior, extra):
    ids=sorted(set(prior)|previous.OLD|previous.LOCAL)
    require(len(ids)==327 and previous.SECTOR<=set(ids),"missing id")
    new=sorted(previous.OLD|previous.LOCAL)
    require(len(set(prior))==298 and len(new)==29,"pilot set")
    plan={}
    for n in proof_export.closure(data,prior):
        rec=data["proofs"][n]
        plan[n]=(rec["source"],rec["report"])
    for n,rec in extra.items():
        require(n not in plan and rec["address"] in new,n)
    return ids,plan,new


def inspect_rows(rows):
    packet=json.loads(gzip.decompress(ARCHIVE.read_bytes()))
    ext=packet["extra"]
    require(digest(encode(ext))==EXTRA,"extra receipts")
    core=packet["previous"]
    ids,plan,new=frame(core,core["pairs"],ext)
    require(set(ext)==set(packet["additional"]),"extra source names")
    for n,item in ext.items():
        source=packet["additional"][n]
        require(digest(source)==item["source"],n)
        plan[n]=(source,item["report"])
    if rows is not None:
        for i in new:
            modules=dict(k.modules(i,rows[i]))
            require(set(modules)=={n for n,item in ext.items() if item["address"]==i},i)
            for name,s in modules.items():
                require(plan[name][0]==s,name)
    for i in ids:
        for s in ("Disk","Matrix"):
            name=k.iv.named(i,s)
            require(name in plan,name)
            need="MatrixExecution.run" if s=="Matrix" else "RowChecks.disk directions"
            require(f"theorem {s.lower()}{i} : {need} ({i} : Address) = true :=" in plan[name][0],name)
    for n,(src,rep) in plan.items():
        require(re.fullmatch(r"(ProofMatrix|ProofDisk|RowDone)\d{4}(Part\d+)?",n),n)
        require(all(dep in plan or dep in {"RowParts","SplitBlocks","RowIntervals","ActiveMatrix"}
                    for dep in re.findall(r"^import CQC\.(\w+)$",src,re.M)),n)
    join=snap.joined(ids,"RestoredRows")
    name,segment=previous.sector_source()
    require(digest(join)==JOINT and digest(segment)==INTERVAL,"changed joint proof")
    print("327 distinct addresses, 1426 remaining. Exact source hashes of both Linux joins matched.")
    return ids,plan,join,segment


def save(rows, log):
    data,saved=snap.inspect()
    prior=sorted(saved+[1283,*range(1307,1315)])
    extra=extension(log)
    ids,plan,new=frame(data,prior,extra)
    keep={n:dict(source=s,report=rep) for n,(s,rep) in plan.items()}
    for n in keep:
        keep[n]["artifact"]=data["proofs"][n]["artifact"]
    additional={n:s for i in new for n,s in k.modules(i,rows[i])}
    packet=dict(previous=dict(pairs=prior,proofs=keep),extra=extra,additional=additional)
    with ARCHIVE.open("xb") as f:
        f.write(gzip.compress(encode(packet).encode(),mtime=0))
    inspect_rows(rows)


def emit(dest):
    ids,plan,join,segment=inspect_rows(None)
    dest.mkdir()
    for n,(src,report) in plan.items():
        f=dest/(n+".lean")
        snap.write(f,src)
        k.cap_replay.validate_report(f,report)
    snap.write(dest/"RestoredRows.lean",join)
    snap.write(dest/"ClosedRows1272To1352.lean",segment)
    print("Emitted",len(plan),"proof modules plus both joins, without running Lean.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    group=ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--record",nargs=2,type=Path,metavar=("INPUTS","LOG"))
    group.add_argument("--emit",type=Path)
    group.add_argument("--check",type=Path,metavar="INPUTS")
    args=ap.parse_args()
    if args.record:
        save(k.archive(args.record[0]),args.record[1])
    elif args.emit:
        emit(args.emit)
    else:
        inspect_rows(k.archive(args.check))
