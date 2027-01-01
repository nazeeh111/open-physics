"""One-platform integration test of the complete first unrestricted block.

The earlier pilots, local work and hosted builds used separate libraries.
The compiler imports every available Linux proof. Only rows with no
corresponding Linux object in the two pinned manifests are rebuilt.
"""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import first_sector
import interval_build
import kernel_batch as k
import row_snapshot as snap
from record_replay import require

PINS={"saved":"0532a8685bba01857f6b5a1656243e1994d86b46cbd29675fe666956ad0c5403",
      "pilot":"5254333790f2b28f8ee67a2b7d71dc578d9945cc7a743018988801976f4a243e"}
SECTOR=set(range(1272,1352))
LOCAL={1299,1300,1301,*range(1292,1297)}
OLD=set(k.remaining_rows.DONE)
OTHER=OLD-SECTOR


def sector_source():
    """Balanced join of 160 exact tests. There is no residual premise."""
    return interval_build.join(1272,1352)


def verify_manifest(root, group):
    folder=root/group
    manifest=folder/"manifest.json"
    require(snap.digest(manifest)==PINS[group],group)
    data=json.loads(manifest.read_text())
    for n,h in data["objects"].items():
        require(re.fullmatch(r"Proof(?:Matrix|Disk)[0-9]{4}(?:Part\d+)?",n),n)
        f=folder/(n+".olean")
        require(not f.is_symlink() and f.is_file() and snap.digest(f)==h,n)
    print(group,len(data["ids"]),"paired rows with",len(data["objects"]),"verified objects.")
    return data


def install(temp,out):
    ids=set()
    for g in PINS:
        data=verify_manifest(temp/"previous",g)
        require(len(set(data["ids"]))==len(data["ids"]) and ids.isdisjoint(data["ids"]),g)
        ids.update(data["ids"])
        for n in data["objects"]:
            src=temp/"previous"/g/(n+".olean")
            (out/"CQC"/src.name).symlink_to(src)
    require(len(ids)==298 and len(SECTOR-ids)==27,"incoming Linux coverage")
    require((OLD | LOCAL).isdisjoint(ids),"duplicate verification")
    require(SECTOR-ids==(OLD & SECTOR)|LOCAL,"unexpected gap")
    return ids


def build(name,body,out,lib):
    source=out/"CQC"/(name+".lean")
    snap.write(source,body)
    cmd=["lean","-j1","-s131072","-DElab.async=false","-DwarningAsError=true",
         "--root="+str(out),"-o",str(source.with_suffix(".olean")),str(source)]
    env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join([str(out),str(lib)]))
    proc=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    rep=k.normalized(proc.stdout.decode())
    print(rep,flush=True)
    require(proc.returncode==0 and source.read_text()==body,name)
    k.cap_replay.validate_report(source,rep)
    print("JOIN",name,snap.digest(source),snap.digest(source.with_suffix(".olean")),flush=True)


def join(temp):
    lib=temp/"library"
    p=json.loads((HERE/"batches/cuts.json").read_bytes())
    k.kernel_library.verify(lib,p["revision"],p["digest"])
    out=temp/"extra"
    (out/"CQC").mkdir(parents=True)
    for obj in (lib/"CQC").glob("*.olean"):
        (out/"CQC"/obj.name).symlink_to(obj)
    done=install(temp,out)
    k.load_blocks(out,lib)
    stage=temp/"inputs"
    stage.mkdir()
    k.run_table.generate(stage)
    rows=k.archive(stage)
    first_sector.audit(first_sector.boxes(rows))
    check=(HERE/"CQC/ClosedRows1272To1352.lean").read_text()
    require(check==sector_source()[1],"interval reconstruction")
    with (out/"accepted.jsonl").open("x") as trace:
        def replay(i):
            require(i not in done and i in OLD | LOCAL, ("unnecessary rebuild",i))
            return k.run_one(lib,out,i,rows[i],trace,1800)
        need=sorted(SECTOR-done)
        print("Rebuild only",need,flush=True)
        for i in need:
            require(replay(i),i)
            done.add(i)
        build(*sector_source(),out,lib)
        print("All 80 rows of U01 are checked in one Lean environment.",flush=True)
        require(len(done)==325,"sector total")
        for i in sorted(OTHER):
            if replay(i):
                done.add(i)
    build("RestoredRows",snap.joined(sorted(done),"RestoredRows"),out,lib)
    print("PROVED",len(done),"IN ONE BUILD",flush=True)
    require(len(done)==327,"missing older row")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--join",type=Path)
    mode.add_argument("--emit",type=Path)
    args=parser.parse_args()
    if args.join:
        join(args.join.resolve())
    else:
        name,body=sector_source()
        snap.write(args.emit/(name+".lean"),body)
