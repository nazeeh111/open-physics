"""One large tail rectangle, using exact intermediate equalities.

At address 1190 the W matrix series has 32,658 terms and the contact
sum has 6,000 terms. The pilot proves a prefix, verifies the endpoint
tests, and leaves one explicitly named transition on each side.
The pilot alone is not counted as a completed row.
"""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import cap_replay
import kernel_batch as k
import kernel_library
from kernel_library import digest
import series_contact
import series_matrix
from record_replay import require

INDEX=1190
UNITS=["SeriesCheckpoint","SingleTail","ContactCheckpoint"]
LEADING={"Matrix":[0,1,4,12,44,108,236], "Disk":[0,1,4,12,28,60,124]}
LENGTH={"Matrix":32658,"Disk":6000}
GENERATORS={"Matrix":series_matrix, "Disk":series_contact}


def segment(side,entry,cuts):
    require(side in LENGTH and cuts[-1]==LENGTH[side],side)
    require(cuts[:len(LEADING[side])]==LEADING[side],"pilot coverage")
    require(entry[0]=="rT03_0001" and entry[1]["leaves"]==1 and
            entry[1]["box"]==[0,729700,99939612,99950000],"input")
    parts=list(GENERATORS[side].row(INDEX,entry,cuts))
    require(len(parts)==len(cuts)+2 and len({n for n,s in parts})==len(parts),"module list")
    return parts


def pilot(side,entry):
    """Leave exactly one transition as a premise, using its actual endpoints."""
    parts=segment(side,entry,[*LEADING[side],LENGTH[side]])
    (pending,statement),(last,actual),(result,body)=parts[-3:]
    assert_name=f"pass{LEADING[side][-1]}to{LENGTH[side]}"
    require(f"theorem {assert_name} : block" in statement,pending)
    need=statement.split("theorem "+assert_name+" : ",1)[1].split(" := by",1)[0]
    goal=side.lower()+str(INDEX)
    name=goal+"_if_suffix"
    body=body.replace("import CQC."+pending+"\n","")
    body=body.replace("theorem "+goal+" : ",f"theorem {name} ({assert_name} : {need}) : ")
    body=body.replace("."+goal+"\n","."+name+"\n")
    require(body.count(assert_name)==2 and body.count(name)==2 and pending not in body,goal)
    return [parts[0],(last,actual),*parts[1:-3],("SeriesPilot"+side,body)]


def prepare(work,libs):
    p=json.loads((HERE/"batches/cuts.json").read_bytes())
    kernel_library.verify(libs,p["revision"],p["digest"])
    require("version 4.19.0," in subprocess.check_output(["lean","--version"],text=True),"compiler")
    pkg=work/"CQC"
    pkg.mkdir(parents=True)
    for f in (libs/"CQC").glob("*.olean"):
        (pkg/f.name).symlink_to(f)
    return dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join([str(work),str(libs)]))


def check(name,body,env,work,save,timeout=1800):
    src=work/"CQC"/(name+".lean")
    obj,log=src.with_suffix(".olean"),src.with_suffix(".txt")
    require(all(not f.exists() and not f.is_symlink() for f in (src,obj,log)),name)
    require(not re.search(r"\b(axiom|unsafe|admit|sorry|sorryAx|ofReduceNat|ofReduceBool|"
                          r"implemented_by|extern|native_decide)\b",body),name)
    with src.open("x") as f:
        f.write(body)
    cmd=["lean","-j1","-s131072","-DElab.async=false","-DwarningAsError=true",
         "--root="+str(work),"-o",str(obj),str(src)]
    print("START",name,flush=True)
    now=time.monotonic()
    try:
        with log.open("xb") as f:
            code=k.compile_module(cmd,env,f,timeout,name)
        report=k.normalized(log.read_text())
        require(code==0 and obj.is_file() and body==src.read_text(),name)
        cap_replay.validate_report(src,report)
    except Exception:
        print("STOP",name,log.read_text(errors="replace")[:1700],flush=True)
        raise
    log.write_text(report)
    item=dict(source=digest(src),object=digest(obj),report=report.strip(),seconds=round(time.monotonic()-now,2))
    for f in (src,obj,log):
        dest=save/"CQC"/f.name
        require(not dest.exists(),f.name)
        shutil.copyfile(f,dest)
        require(digest(f)==digest(dest),f.name)
    print("ACCEPTED",name,json.dumps(item,sort_keys=True),flush=True)
    return item


def finish(save,items):
    if not items:
        return
    path=save/"manifest.json"
    with path.open("x") as f:
        f.write(json.dumps(items,sort_keys=True,indent=1)+"\n")
    print("SERIES",digest(path),len(items),"modules.",flush=True)


def import_objects(store,expected,pkg,sources):
    """Only import approved objects whose exact source is generated anew."""
    manifest=store/"manifest.json"
    require(digest(manifest)==expected,"series manifest")
    records=json.loads(manifest.read_bytes())
    for n,info in records.items():
        require(n in sources,n)
        src,obj,log=[store/"CQC"/(n+suffix) for suffix in (".lean",".olean",".txt")]
        require(all(p.is_file() and not p.is_symlink() for p in (src,obj,log)),n)
        require(digest(src)==info["source"] and src.read_text()==sources[n],n)
        require(digest(obj)==info["object"] and log.read_text().strip()==info["report"],n)
        cap_replay.validate_report(src,log.read_text())
        (pkg/obj.name).symlink_to(obj)
    return records


def basic():
    return [(n,(HERE/"CQC"/(n+".lean")).read_text()) for n in UNITS]


def pilot_tasks(entry):
    yield from basic()
    for side in ["Matrix","Disk"]:
        yield from pilot(side,entry)


def run_pilot(temp):
    work,save=temp/"series-work",temp/"series"
    env=prepare(work,temp/"library")
    (save/"CQC").mkdir(parents=True)
    dest=temp/"inputs"
    dest.mkdir()
    k.run_table.generate(dest)
    entry=k.archive(dest)[INDEX]
    items={}
    try:
        for name,body in pilot_tasks(entry):
            items[name]=check(name,body,env,work,save)
    finally:
        finish(save,items)
    print("Only the two displayed suffixes remain in the pilot. The row is still open.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pilot",type=Path)
    mode.add_argument("--emit",nargs=2,type=Path,metavar=("INPUTS","OUTPUT"))
    args=parser.parse_args()
    if args.pilot:
        run_pilot(args.pilot.resolve())
    else:
        initial,final=args.emit
        entry=k.archive(initial)[INDEX]
        final.mkdir()
        for n,s in pilot_tasks(entry):
            (final/(n+".lean")).write_text(s)
        print("Generated the two conditional proofs without running Lean.")
