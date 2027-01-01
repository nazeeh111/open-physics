"""Recreate the missing Linux object files from the first two pilots.

Only these nine rows lack saved binaries from their earlier Linux runs.
Never rebuild a row handled in the other session. The final join uses
the exact same report names and sources as the original builds.
"""
from pathlib import Path
from hashlib import sha256
import json
import os
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import row_snapshot as snap
from kernel_batch import compile_module, normalized

FIRST = [1283,*range(1307,1315)]


def run(base, out, dest):
    data, saved = snap.inspect()
    all_linux = sorted(saved+FIRST)
    remaining = set(data["pairs"])-set(all_linux)
    snap.check(remaining=={*range(1292,1297),1299,1300,1301}, "project division")
    snap.check(not set(FIRST).intersection(saved),"unexpected existing object")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out),str(base)]))
    target = out/"CQC"
    dest.mkdir()
    names = {}

    def verify(n,source,report=None):
        src = target/(n+".lean")
        obj = target/(n+".olean")
        snap.check(not any(x.exists() or x.is_symlink() for x in [src,obj]),n)
        snap.write(src, source)
        cmd=["lean","-j1","-s131072","-DwarningAsError=true","--root="+str(out),
             "-o",str(obj),str(src)]
        log = src.with_suffix(".txt")
        with log.open("xb") as handle:
            code=compile_module(cmd,env,handle,2400,n)
        text=normalized(log.read_text())
        print(n,text,flush=True)
        snap.check(code==0 and src.read_text()==source and obj.is_file(),n)
        snap.validate_report(src,text)
        snap.check(report is None or report==text.strip(),n)
        print("Checked",n,snap.digest(src),snap.digest(obj),flush=True)
        return obj
    for i in FIRST:
        for side in ("Matrix","Disk"):
            n=f"Proof{side}{i:04d}"
            rec=data["proofs"][n]
            snap.check(rec["job"] in (164001094907,164076741673),n)
            obj=verify(n,rec["source"],rec["report"])
            p=dest/obj.name
            p.write_bytes(obj.read_bytes())
            names[n]=snap.digest(p)
    combined=snap.joined(all_linux,"LinuxRows")
    verify("LinuxRows",combined)
    manifest = json.dumps(dict(ids=FIRST,objects=names),sort_keys=True,indent=1)+"\n"
    snap.write(dest/"manifest.json",manifest)
    print("First pilot objects",sha256(manifest.encode()).hexdigest(),flush=True)
    print("All Linux pairs",len(all_linux),sha256(combined.encode()).hexdigest(),flush=True)


if __name__=="__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:]))
