"""Verify the unchanged matrix test using the packed upper triangle.

SparseWeight through LaneEntry and SignedPairs through SchurPass are due
to the physical session. The packed jet algebra comes from the disk
checker. Preserve every original record, guard, plan, witness and join.
Only the proofs of the two table facts and the two pivot tests change.
"""
from pathlib import Path
import re
import sys
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from record_replay import require
from triangle_rows import steps as triangle
from entry_jets import NS, source

EXTRA=["SparseWeight","ScaledAtom","LaneShortcut","LaneSum","LaneEntry",
       "SignedPairs","PairBox","PairPivots","SchurPass"]
LANES=["MovingCheckpoint","MovingKeys","LaneDigits","LaneProduct","LaneSigns",
       "LaneSizes","LaneArithmetic","LaneJet"]
BATCHES=("wordpilot","matrixfast","wordc","matrixalpha")
ASSIGNED=frozenset(i for tag in BATCHES
    for i in json.loads((HERE/"batches"/(tag+".json")).read_bytes())["addresses"])


def transform(i,entry,stream):
    root=f"ProofMatrix{i:04d}"
    label,record=entry[:2]
    count=record["leaves"]
    changed=set()
    for name,body in stream:
        m=re.fullmatch(root+r"Part([1-9]\d*)00(11|12|20|30)",name)
        if m is None:
            yield name,body
            continue
        j=int(m[1])-1
        tag=m[2]
        require(0<=j<count and (j,tag) not in changed,name)
        changed.add((j,tag))
        base=name[:-2]+"10"
        ns=NS+f".Jet{i}Cell{j}"
        require(body.startswith("import CQC."+base+"\n") and
                body.count("namespace "+ns+"\n")==1 and body.count("decide +kernel")==1,name)
        if tag in ("11","12"):
            side="low" if tag=="11" else "high"
            pre=f"theorem {side}0Pass : {side}0 witnessN witnessD = true := by\n"
            require(body==source([base],pre+"  decide +kernel",side+"0Pass",ns),name)
            yield name,source([base,"SchurPass"],pre+f"""  unfold {side}0 Blocks.{side}
  rw [← quickPass_eq]
  decide +kernel""",side+"0Pass",ns)
        else:
            k,flag=("N","false") if tag=="20" else ("D","true")
            eq=f"theorem table{k} : active {label} datum0 {flag} = witness{k} :="
            require(eq in body and "Triangle.restore" in body,name)
            text=f"""theorem packed{k} :
    ∀ i j, PackedSum.test {label} datum0 {flag} witness{k} i j = true := by
  decide +kernel

{eq}
  PackedSum.correct packed{k}"""
            yield name,source([base,"LaneEntry"],text,"table"+k,ns)
    require(len(changed)==count*4,"missing table or pivot check")


def steps(i,entry,guards):
    yield from transform(i,entry,triangle(i,entry,guards))
