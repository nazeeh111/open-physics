"""Check the missing suffixes of both recurrences at address 1190.

The pilot and the final verification use the identical first blocks. On
a source build the final theorem is CQC.Cover.Boxes.Recorded.Concrete.Kernel.verified1190.
No information from the pilot is required when building from source.
"""
from pathlib import Path
import argparse
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import series_blocks as b
import kernel_batch as k
import interval_build
import radial_library as replay
from record_replay import require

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


def trial_sources(entry):
    sources=dict(b.pilot_tasks(entry))
    require(len(sources)==21,"pilot files")
    return sources


def generate(temp):
    dest=temp/"inputs"
    dest.mkdir()
    k.run_table.generate(dest)
    return k.archive(dest)[b.INDEX]


def run(temp):
    work,save=temp/"series-work",temp/"suffix"
    env=b.prepare(work,temp/"library")
    (save/"CQC").mkdir(parents=True)
    entry=generate(temp)
    plan=files(entry)
    trial=trial_sources(entry)
    verified=b.import_objects(temp/"series",PILOT,work/"CQC",trial)
    require(set(verified)==set(trial),"pilot closure")
    print("Verified all 21 pilot inputs. Reusing",len(set(plan)&set(verified)),"in this proof.",flush=True)
    accepted={}
    try:
        for name,body in plan.items():
            if name not in verified:
                accepted[name]=b.check(name,body,env,work,save)
    finally:
        b.finish(save,accepted)
    require(set(plan)<=set(verified)|set(accepted),"incomplete series")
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
