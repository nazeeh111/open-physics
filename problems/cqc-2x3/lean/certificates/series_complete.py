"""Verify both recurrences and replay every declaration at address 1190.

The pilot and the final verification use the identical first blocks. On
a source build the final theorem is CQC.Cover.Boxes.Recorded.Concrete.Kernel.verified1190.
No information from the pilot is required when building from source.
"""
from pathlib import Path
import argparse
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import series_blocks as b
import kernel_batch as k
import interval_build
import radial_library as replay
from record_replay import require

SUFFIX="4b238a6ad6f241ae2af170044164ba0332a79deeed44e84c37027beb3bb6f154"
WIDTH={"Matrix":512,"Disk":192}
PILOT="fbd3a0d676806f94953584153f25b1095041b9e55a1ce2ec418ad8daaf72f025"


def cuts(side):
    p=b.LEADING[side].copy()
    p+=list(range(p[-1]+WIDTH[side],b.LENGTH[side],WIDTH[side]))+[b.LENGTH[side]]
    require(p==sorted(set(p)) and sum(h-l for l,h in zip(p,p[1:]))==b.LENGTH[side],side)
    return p


def files(entry):
    plan=b.basic()
    for side in ["Matrix","Disk"]:
        tasks=b.segment(side,entry,cuts(side))
        pilot=b.pilot(side,entry)
        complete=dict(tasks)
        for n,s in pilot[:-1]:
            require(complete[n]==s,n)
        plan.extend(tasks)
    plan.append(("RowDone1190",k.pair(b.INDEX)))
    require(len(plan)==len(dict(plan)),"duplicate name")
    return dict(plan)


def generate(temp):
    dest=temp/"inputs"
    dest.mkdir()
    k.run_table.generate(dest)
    return k.archive(dest)[b.INDEX]


def reusable(d,pin,expected,out,plan,headers):
    """Only reuse proof terms with the identical source, object and report.

    The four new definitions are written out without equation-compiler
    helpers. Old objects for these four modules are never imported.
    The kernel subsequently checks every proof in the new environment.
    """
    manifest=d/"manifest.json"
    require(b.digest(manifest)==pin,d.name)
    saved=json.loads(manifest.read_bytes())
    require(set(saved)==expected,"job membership")
    used=set()
    for name,rec in saved.items():
        if name in headers or name not in plan:
            continue
        src,obj,log=[d/"CQC"/(name+ext) for ext in (".lean",".olean",".txt")]
        require(all(p.is_file() and not p.is_symlink() for p in (src,obj,log)),name)
        require(src.read_text()==plan[name] and b.digest(src)==rec["source"],name)
        require(b.digest(obj)==rec["object"] and log.read_text().strip()==rec["report"],name)
        b.cap_replay.validate_report(src,log.read_text())
        (out/obj.name).symlink_to(obj)
        used.add(name)
    print("REUSE",d.name,len(used),pin,flush=True)
    return used


def restore(temp,work,plan):
    headers=set(b.UNITS)|{"ProofMatrix1190Part50000"}
    first=set(b.UNITS)|{"SeriesPilotMatrix","SeriesPilotDisk"}
    for side in ["Matrix","Disk"]:
        start=f"Proof{side}1190Part"
        first.update(start+str(i) for i in [*range(50000,50007),99999])
    require(len(first)==21 and len(plan)==117,"pilot size")
    p=reusable(temp/"series",PILOT,first,work/"CQC",plan,headers)
    q=reusable(temp/"suffix",SUFFIX,set(plan)-first,work/"CQC",plan,headers)
    require(len(p)==15 and len(q)==98 and not p&q,"proof inputs")
    require(p|q==set(plan)-headers,"statement inventory")
    return headers


def run(temp):
    work,save=temp/"series-work",temp/"headers"
    env=b.prepare(work,temp/"library")
    (save/"CQC").mkdir(parents=True)
    entry=generate(temp)
    plan=files(entry)
    headers=restore(temp,work,plan)
    accepted={}
    try:
        for name,body in plan.items():
            if name in headers:
                accepted[name]=b.check(name,body,env,work,save)
    finally:
        b.finish(save,accepted)
    require(set(accepted)==headers,"incomplete headers")
    replay.audit(work,temp/"library",list(plan))
    print("PROVED",b.INDEX,"in",len(plan),"modules. Both original tests verified.",flush=True)


def audit(temp):
    """Read the original proof objects in dependency order with no declarations skipped."""
    inputs=k.archive(temp/"inputs")[b.INDEX]
    replay.audit(temp/"series-work",temp/"library",list(files(inputs)))


def emit(inputs,dest):
    plan=files(k.archive(inputs)[b.INDEX])
    dest.mkdir()
    for name,s in plan.items():
        with (dest/(name+".lean")).open("x") as f:f.write(s)
    print("Emitted",len(plan),"sources without running Lean.")


def prepare(dest):
    interval_build.prepare(dest,1307,1315)
    for name,source in files(k.archive(dest)[b.INDEX]).items():
        with (dest/"CQC"/(name+".lean")).open("x") as f:f.write(source)
    print("In the prepared project build CQC.RowDone1190.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    op=p.add_mutually_exclusive_group(required=True)
    op.add_argument("--run",type=Path)
    op.add_argument("--audit",type=Path)
    op.add_argument("--emit",nargs=2,type=Path,metavar=("INPUTS","OUTPUT"))
    op.add_argument("--prepare",type=Path)
    a=p.parse_args()
    if a.run:
        run(a.run.resolve())
    elif a.audit:
        audit(a.audit.resolve())
    elif a.emit:
        emit(*a.emit)
    else:
        prepare(a.prepare.resolve())
