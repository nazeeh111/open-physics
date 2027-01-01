"""Consecutive checkpoints for the original one-leaf tail matrices.

No order, cut or endpoint can be chosen by the scheduler. A shared
contact is used only when the recorded reverse direction has no cut
in the two base variables and all its tickets use the same order.
"""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from record_replay import require
import series_matrix
import series_contact


def cuts(n,maximum):
    require(type(n) is int and n>=2 and maximum>=2,n)
    length=min(maximum,(n+1)//2)
    ends=[*range(0,n,length),n]
    require(len(ends)>=3 and sum(b-a for a,b in zip(ends,ends[1:]))==n,ends)
    return ends


def choices(i,entry):
    if not 992<=i<1272 or i in {992,1022,1023}:
        return ""
    name,plan,back,front=entry
    require(name.startswith("rT") and front is None,i)
    lines=back.splitlines()
    require(plan["leaves"]>=1,i)
    shared=all(l=="u" or l.startswith("p ") for l in lines)
    return "M"+("D" if shared else "")


def generate(i,entry,stage):
    require(stage in (0,1) and "MD"[stage] in choices(i,entry),i)
    side=["Matrix","Disk"][stage]
    if i==1190:
        import series_complete
        ends=series_complete.cuts(side)
    elif stage==0:
        ends=cuts(entry[1]["terms"][3],512)
    else:
        orders={int(l.split()[1]) for l in entry[2].splitlines() if l.startswith("p ")}
        require(len(orders)==1,i)
        ends=cuts(orders.pop(),192)
    emit=series_contact if stage else series_matrix
    if stage==0 and entry[1]["leaves"]>1:
        import tail_leaves
        yield from tail_leaves.emit(i,entry,ends)
    elif stage==1 and i!=1190:
        from horizontal_split import split
        yield from split(i,entry,list(emit.row(i,entry,ends)))
    else:
        yield from emit.row(i,entry,ends)


def install(out,lib):
    import sector_replay
    for n in ("SeriesCheckpoint","SingleTail","ContactCheckpoint"):
        sector_replay.build(n,(HERE/"CQC"/(n+".lean")).read_text(),out,lib)
