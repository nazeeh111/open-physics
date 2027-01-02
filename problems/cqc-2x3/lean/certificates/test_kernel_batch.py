"""Check all 1,753 inputs and the actual proof graph of any scheduled rows.

The number of internal modules varies with the matrix cuts and the disk
leaves. Every row must end in two tests at the requested address and one
application of their conjunction.
"""
from pathlib import Path
import sys
import json
import re
from collections import Counter

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch as k
import disk_frontier
from record_replay import require


def proof_graph(i,row,sources=None):
    if sources is None:
        sources=k.modules(i,row)
    names=[n for n,s in sources]
    require(len(names)==len(set(names)),("duplicate module",i))
    known={"RowIntervals","RowParts","SplitBlocks","ActiveMatrix","ParsedDisk","ReadChunks",
           "SeriesCheckpoint","SingleTail","ContactCheckpoint","ProbeSplit","MovingKeys","TailPlan","FastTrials","GainCheckpoint","ContactPath","Visit","BlockAssembly","LaneMotion","JetTriangle","LaneCost","LaneEntry","SchurPass"}
    suffix=f"{i:04d}"
    matrix,disk,done=[s+suffix for s in ("ProofMatrix","ProofDisk","RowDone")]
    require(names[-1]==done and all(n in names for n in [matrix,disk]),("unfinished",i))
    for n,s in sources:
        require(re.fullmatch(r"(ProofDisk|ProofMatrix|RowDone)"+suffix+r"(Part[0-9]+)?",n),n)
        require(s.endswith("\n") and "#print axioms " in s,n)
        deps=set(re.findall(r"^import CQC\.(\w+)$",s,re.M))
        require(deps and deps<=known,(n,deps-known))
        known.add(n)
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|"
                              r"axiom|unsafe|implemented_by|extern)\b",s),n)
        if n==matrix:
            require(f"theorem matrix{i} : MatrixExecution.run ({i} : Address) = true" in s,n)
        elif n==disk:
            require(f"theorem disk{i} : RowChecks.disk directions ({i} : Address) = true" in s,n)
        elif n==done:
            require(deps=={matrix,disk} and s==k.pair(i),n)
    return len(sources)


def check(rows, requests=()):
    expected=set(range(k.iv.WIDTH))-k.RESERVED
    groups=k.partition(rows,sorted(expected),24)
    require(sorted(sum(groups,[]))==sorted(expected),"table coverage")
    for bad in [[0,0],[0,1,True],[72],[1292],[1299],[1307],[-1],[1753]]:
        try:
            k.partition(rows,bad,1)
        except (ValueError,RuntimeError):
            pass
        else:
            raise ValueError("accepted invalid or repeated request")
    totals=Counter()
    for i,(name,r,back,front) in enumerate(rows):
        require(bool(front)==(name[1]!="T"),name)
        n=k.count(k.matrix_tree(r["tree"]))
        require(n==r["leaves"],name)
        totals["leaves"]+=n
        for s in (back,front):
            if s is not None:
                require(k.cells(s)==k.count(k.read_tree(s)),name)
                totals["cells"]+=k.cells(s)
                totals["directions"]+=1
    require((totals["directions"],totals["cells"],totals["leaves"])==(3226,516698,5608),totals)
    print("Every matrix leaf and disk cell accounted for:",dict(totals),flush=True)
    pending=set()
    for p in requests:
        cfg=json.loads(Path(p).read_bytes())
        parts=k.partition(rows,cfg["addresses"],cfg["bins"])
        group=sum(parts,[])
        require(sorted(group)==sorted(cfg["addresses"]),"partition")
        require(set(group).isdisjoint(pending),"requests overlap")
        pending.update(group)
    if not requests:
        pending=expected
    # Test both positive and invalid boundaries of the weighted splitter.
    for budget in [0,-1]:
        try:
            disk_frontier.make(1,rows[1],restored={},budget=budget)
        except (ValueError,RuntimeError):
            pass
        else:
            raise ValueError("accepted nonpositive budget")
    n=0
    for i in sorted(pending):
        n+=proof_graph(i,rows[i])
    print("Validated",n,"generated modules covering",len(pending),"requests.")
    print("The graph check does not evaluate the numerical theorems.")


if __name__=="__main__":
    check(k.archive(Path(sys.argv[1])),sys.argv[2:])
