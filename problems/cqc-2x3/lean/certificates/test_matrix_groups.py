"""Check the two-way build schedule independently of the Lean decisions."""
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch as k
import cut_jets
import block_join
from record_replay import require


def compare(i,entry):
    guards={n:t for stage,n,t in k.stages(i,entry,original=True) if stage==0}
    old=list(cut_jets.steps(i,entry,guards))
    new=list(block_join.steps(i,entry,guards))
    require([a for a,_ in old]==[a for a,_ in new],"renumbered")
    diff=[x for (x,y),(_,z) in zip(old,new,strict=True) if y!=z]
    require(len(diff)==2*entry[1]["leaves"] and
            all(n.endswith(("0010","0099")) for n in diff),"other changes")
    stream=[(0,n,t) for n,t in new]
    require(list(k.ready_groups(iter(stream),False))==[[s] for s in stream],"serial order")
    pairs=list(k.ready_groups(iter(stream),True))
    require([x for g in pairs for x in g]==stream,"lost or repeated")
    require(sum(len(g)>1 for g in pairs)==7*entry[1]["leaves"],"wrong grouping")
    known={"SplitBlocks","BlockAssembly","RowParts","RowIntervals","ActiveMatrix"}
    for group in pairs:
        for stage,n,s in group:
            deps=set(re.findall(r"^import CQC\.(\w+)$",s,re.M))
            require(deps and deps<=known,(n,deps-known))
        known.update(n for _,n,s in group)
    a,b=next(u for u in pairs if len(u)==2)
    for bad in [[a,a],[a,(b[0],b[1],"import CQC."+a[1]+"\n"+b[2])]]:
        try:
            list(k.ready_groups(iter(bad),True))
        except (RuntimeError,ValueError):
            pass
        else:
            raise ValueError("accepted duplicate or dependent jobs")
    print(i,"leaves",entry[1]["leaves"],"sources",len(new),"sibling pairs",7*entry[1]["leaves"])


if __name__=="__main__":
    rows=k.archive(Path(sys.argv[1]))
    for i in sorted(block_join.FRESH):
        compare(i,rows[i])
