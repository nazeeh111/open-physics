"""Verify further jobs from short receipts pinned to the 1,049-row archive.

The compressed files contain no proof terms and cannot close a goal.
A clean build reconstructs the requested Lean source from the original
records. The Linux join reads the same source bytes from the compilation
directories. Both routes check every source digest and the exact list
of theorem names and axiom reports. Only the compiled Lean theorems
are imported by the final proof.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import gzip
import json
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch as k
import row_snapshot as ledger
from record_replay import require

PIN="73b6367ccd80a15b1809fdfd79f68be62ea40facafb4c5114810b06332d2936d"
SEED=HERE/"current/radial-proofs.json.gz"
PATH=re.compile(r"cqc-results-(\d+)-(\d+)-1")
HEX=re.compile(r"[0-9a-f]{64}")


def canonical(records):
    return (json.dumps(records,sort_keys=True,indent=1)+"\n").encode()


def job_info(job,rows=None):
    require(set(job)=={"job","key","digest","batch","revision","assigned","records"},"fields")
    tag=job["batch"]
    m=PATH.fullmatch(job["key"])
    require(m and re.fullmatch(r"[a-z0-9]+",tag),"invalid receipt")
    require(type(job["job"]) is int and job["job"]>0 and re.fullmatch(
        r"[0-9a-f]{40}",job["revision"]),"job identity")
    cfg=json.loads((HERE/"batches"/(tag+".json")).read_bytes())
    part=int(m[2])
    group=job["assigned"]
    require(group and 0<=part<cfg["bins"] and len(group)==len(set(group))
            and all(type(i) is int and 0<=i<1753 and i in cfg["addresses"] for i in group),
            "invalid assignment")
    if rows is not None:
        require(k.partition(rows,cfg["addresses"],cfg["bins"])[part]==group,
                "job partition disagrees with input")
    records=job["records"]
    require(records and sha256(canonical(records)).hexdigest()==job["digest"],"manifest")
    for n,t in records.items():
        index=ledger.MODULE.fullmatch(n)
        require(index and t["name"]==n and int(index[2])==t["address"]
                and t["address"] in group and HEX.fullmatch(t["source"])
                and HEX.fullmatch(t["artifact"]),n)
        role=index[1]
        requested=cfg.get("only",{}).get(str(t["address"]),"MD")
        require(requested in ("MD","M","D") and
                (requested=="MD" if role=="RowDone" else role[5] in requested),n)
        if rows is not None:
            require(rows[t["address"]][0]==t["label"],n)
        lines=t["report"].splitlines()
        require(lines,n)
        for line in lines:
            q=re.match(r"^'([\w.]+)' ",line)
            require(q and ledger.exact_report(q[1],line),n)
    return {a:job[a] for a in ("job","key","digest")}


def baseline():
    require(sha256(SEED.read_bytes()).hexdigest()==PIN,"changed reference archive")
    data,_=ledger.inspect(SEED)
    require(len(data["pairs"])+len(data["earlier"])==1049,"reference scope")
    return data


def merge(data,jobs,rows=None):
    """Plan the union without treating an isolated part as a closed side."""
    entries=data["proofs"]
    seen={c["job"] for c in data["caches"]}
    keys={c["key"] for c in data["caches"]}
    wanted=defaultdict(dict)
    pending={}
    for job in jobs:
        c=job_info(job,rows)
        require(c["job"] not in seen and c["key"] not in keys,"job already present")
        seen.add(c["job"])
        keys.add(c["key"])
        data["caches"].append(c)
        for name,r in job["records"].items():
            require(name not in entries and name not in pending and
                    r["address"] not in data["earlier"] and
                    r["address"] not in k.PARTNER,("duplicate proof",name))
            pending[name]=dict(report=r["report"],job=c["job"],
                               sha256=r["source"],artifact=r["artifact"])
            wanted[r["address"]][name]=r["source"]
    both=set(data["pairs"])
    evidence={side:both|set(data["single"][side]) for side in "MD"}
    for n in pending:
        q=ledger.MODULE.fullmatch(n)
        if q[1]!="RowDone" and not q[3]:
            evidence[q[1][5]].add(int(q[2]))
    paired=evidence["M"]&evidence["D"]
    require(both<=paired and not paired&set(data["earlier"]),"coverage")
    data["pairs"]=sorted(paired)
    data["single"]={s:sorted(evidence[s]-paired) for s in "MD"}
    data["caches"].sort(key=lambda q:q["job"])
    entries.update(pending)
    return wanted


def records(folder):
    paths=sorted(folder.glob("job-*.json.gz"))
    require(paths,"empty ledger")
    for f in paths:
        j=json.loads(gzip.decompress(f.read_bytes()))
        require(f.name=="job-"+str(j["job"])+".json.gz",f.name)
        yield j


def propose(i,entry,targets):
    """Use only the requested side if the other is a long calculation."""
    import mixed_disk
    need_m=any(n.startswith("ProofMatrix") for n in targets)
    need_d=any(n.startswith("ProofDisk") for n in targets)
    if need_m:
        for stage,name,body in k.stages(i,entry,single_step=True):
            require(stage==0,name)
            yield name,body
            if name==f"ProofMatrix{i:04d}":
                break
    if need_d:
        if i in mixed_disk.MIXED:
            yield from mixed_disk.generate(i,entry)
        else:
            for stage,name,body in k.stages(i,entry,single_step=True):
                if stage==1:
                    yield name,body
    if f"RowDone{i:04d}" in targets:
        yield f"RowDone{i:04d}",k.pair(i)


def restore(data,wanted,*,rows=None,storage=None):
    require((rows is None)!=(storage is None),"select exactly one source route")
    entries=data["proofs"]
    cache={q["job"]:q["key"] for q in data["caches"]}
    count=0
    for i,hashes in sorted(wanted.items()):
        if rows is not None:
            stream=propose(i,rows[i],hashes)
        else:
            def stored(n):
                file=storage/cache[entries[n]["job"]]/"CQC"/(n+".lean")
                require(file.is_file() and not file.is_symlink(),file)
                return file.read_bytes().decode()
            stream=((n,stored(n)) for n in hashes)
        found=set()
        for name,body in stream:
            if name not in hashes:
                continue
            require(name not in found and sha256(body.encode()).hexdigest()==hashes[name],
                    ("fresh source mismatch",name))
            found.add(name)
            require("source" not in entries[name],name)
            entries[name]["source"]=body
        require(found==set(hashes),("incomplete regeneration",i))
        count+=len(found)
        if count//1000>(count-len(found))//1000:
            print("Regenerated or restored",count,"additional sources",flush=True)
    ledger.inspect_data(data)
    print("Matched",count,"new sources at",len(wanted),"addresses.",flush=True)
    return data
