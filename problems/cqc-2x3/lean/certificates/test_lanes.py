"""Replay the packed arithmetic and compare with actual motion checkpoints.

The equations for every block are about the unmodified grid arithmetic.
The checker trust boundary is the same as in kernel_batch.py. The Python
reference only proposes right hand sides, including negative controls.
"""
from pathlib import Path
import gzip
import hashlib
import json
import os
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import motion as m
import probe_blocks
import disk_frontier as frontier
import kernel_batch as k
import kernel_library as library
import sector_replay as compiler
import radial_library
from record_replay import require

MODS=["MovingCheckpoint","MovingKeys","GainCheckpoint","LaneDigits","LaneProduct",
      "LaneSigns","LaneSizes","LaneArithmetic","LaneJet","LaneMotion"]
NS="CQC.Cover.Grid.Lanes.RealTests"


def timing(n,s,out,lib):
    start=time.monotonic()
    print("Checking",n,flush=True)
    compiler.build(n,s,out,lib)
    print("SECONDS",n,round(time.monotonic()-start,2),flush=True)


def emit(i,entry,bits,mode,steps):
    cells=frontier.tickets(entry)
    sel=cells["10"+bits]
    require(sel[2] in ("M","G"),sel)
    tag,order,a,n,r,b=ticket=probe_blocks.parse(sel)
    S,T,W,R=m.point(entry[1]["box"],bits,b)
    if tag=="G":
        R=T*(m.constant(b)*m.constant(b))
    vals=S,T,W,R
    chain=next(c for c in probe_blocks.chains(ticket,vals) if c[3]==mode)
    sign,at,args,ty,rule,count,v,step,inputs=chain
    require(0<=steps<=count,(steps,count))
    before=0 if steps<=128 else count-steps
    require(before+steps<=count,steps)
    for j in range(before):
        v=step(*inputs,j,v)
    initial=v
    for j in range(before,before+steps):
        v=step(*inputs,j,v)
    kid=f"Actual{mode}{i}Steps{steps}"
    ns=NS+"."+kid
    tick={"Forward":"forward","Reverse":"reverseStep","Extra":"gainStep"}[mode]
    body="\n".join(f"noncomputable def {p} : J := {val}" for p,val in zip("STWR",vals))
    body+=f"""

noncomputable def start : Motion.{ty} := {m.literal(initial)}
noncomputable def finish : Motion.{ty} := {m.literal(v)}

theorem original :
    Motion.block (Motion.{tick} {args}) {before} start {steps} = finish :=
  {mode}.verify (by decide +kernel)

theorem reject_changed :
    (Motion.block (Motion.{tick} {args}) {before} start {steps}).left ≠
      J.point (1234567890123456789) := by
  rw [original]
  decide +kernel"""
    return kid,script(ns,["LaneMotion"],body,["original","reject_changed"])


def script(ns,imports,body,names):
    return "".join("import CQC."+dep+"\n" for dep in imports)+f"""
noncomputable section
namespace {ns}
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
set_option maxHeartbeats 1600000000
set_option maxRecDepth 131072
set_option synthInstance.maxSize 8192

{body}

end {ns}
"""+"".join(f"#print axioms {ns}.{n}\n" for n in names)


def controls():
    body="""noncomputable def test (x : ℤ) := Word.wrap (J.point x)

theorem edges :
    (test (-(2^92))).ok = true ∧ (test (2^92-1)).ok = true ∧
    (test (-(2^92)-1)).ok = false ∧ (test (2^92)).ok = false := by
  decide +kernel

theorem overflow :
    ((test (2^92-1)).plus (test 1)).ok = false ∧
    ((test (-(2^92))).minus (test 1)).ok = false ∧
    ((test (2^91)).times (test (unit+unit))).ok = false ∧
    ((test 0).times (test (2^92))).ok = false := by
  decide +kernel

theorem halfway :
    ((test (-1)).times (test 4398046511104)).extract.poly.a = 0 ∧
    ((test 1).times (test 4398046511104)).extract.poly.a = 1 ∧
    ((test (-3)).times (test 4398046511104)).extract.poly.a = -1 := by
  decide +kernel"""
    return script(NS+".Edge",["LaneMotion"],body,["edges","overflow","halfway"])


def examples():
    base=HERE.parent.parent/"checks/cover"
    pins={key:h for h,key in (s.split("  ") for s in (base/"inputs.sha256").read_text().splitlines())}
    boxes=[]
    for p in sorted((base/"tiles").glob("*.gz")):
        require(library.digest(p)==pins["anc/tiles/"+p.name],p)
        boxes.extend(b for b,r in json.load(gzip.open(p))["rectangles"])
    tails=sorted(json.load(gzip.open(HERE/"disk-tail.json.gz")))
    require(len(boxes)==1753 and len(tails)==280,"inventory")
    def entry(i):
        key,rev,mode,data=tails[i-992]
        require(rev==1 and mode=="tight",key)
        return ("r"+key,dict(box=boxes[i]),data,None)
    a=entry(1268)
    bits="1111101"
    require(m.line(a[2],bits)[1:3]==(444,444),"probe")
    b=entry(1015)
    other=[k[2:] for k,t in frontier.tickets(b).items() if t and t[2]=="G" and t[4]=="414"]
    require(len(other)==1,other)
    yield "LaneEdges",controls()
    for ty,steps in [("Forward",0),("Forward",1),("Forward",128),("Reverse",128)]:
        yield emit(1268,a,bits,ty,steps)
    yield emit(1015,b,other[0],"Extra",128)
    yield emit(1268,a,bits,"Forward",256)
    yield emit(1268,a,bits,"Reverse",256)


def main(temp):
    lib=temp/"library"
    out=temp/"packed"
    cfg=json.loads((HERE/"batches/visits.json").read_bytes())
    library.verify(lib,cfg["revision"],cfg["digest"])
    (out/"CQC").mkdir(parents=True,exist_ok=False)
    for obj in (lib/"CQC").glob("*.olean"):
        (out/"CQC"/obj.name).symlink_to(obj)
    # Load the same two source-verified matrix support modules as the
    # original scheduler. Neither of them contains numerical decisions.
    k.load_blocks(out,lib)
    for n in MODS:
        timing(n,(HERE/"CQC"/(n+".lean")).read_text(),out,lib)
    radial_library.audit(out,lib,MODS)
    tests=[]
    for n,src in examples():
        timing(n,src,out,lib)
        tests.append(n)
    radial_library.audit(out,lib,tests)
    print("Accepted all signed endpoint, overflow, tie and series checks.",flush=True)


if __name__=="__main__":
    if sys.argv[1]=="--source-check":
        print([(n,len(s)) for n,s in examples()])
    else:
        main(Path(sys.argv[1]).resolve())
