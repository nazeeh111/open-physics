"""Prove a long disk string by parsing complete subtrees at the original depth.

Every record ends with a newline. The lengths below affect only the split
into source files. Lean checks the exact string, every token, every join
and the return of an arbitrary unconsumed suffix.
"""
from pathlib import Path
import sys
import json
from dataclasses import dataclass

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import typed_disk
from record_replay import require

NS=typed_disk.NS+".Fragments.Parsed"
AXIS={v:k for k,v in typed_disk.NODES.items()}


@dataclass(frozen=True)
class Part:
    symbol: str
    code: str
    cell: str
    proof: str
    depth: int

    def print_def(self):
        tag=self.symbol
        return f"""noncomputable def raw{tag} : String := {self.code}
noncomputable def cell{tag} : Cell Ticket := {self.cell}
theorem parse{tag} : Input.Parts.Parses {self.depth} raw{tag} cell{tag} :=
  {self.proof}
"""


def components(text,prefix,bound):
    lines=text.splitlines(keepends=True)
    require(all(t.endswith("\n") for t in lines) and bound>=128,"line ends")
    blocks,joins=[],[]
    def visit(t,start,bits):
        depth=80-len(bits)
        require(depth>0,"height")
        tag=prefix+str(len(bits))+"_"+(bits or "r")
        count=2*typed_disk.count(t)-1
        end=start+count
        s="".join(lines[start:end])
        require(count>0 and end<=len(lines),"size")
        if len(s)<=bound or isinstance(t,str):
            require(typed_disk.parse(s)==t,"boundary")
            part=Part(tag,json.dumps(s),typed_disk.literal(t),"⟨rfl,fun _ => rfl⟩",depth)
            blocks.append(part)
        else:
            axis=AXIS[t[0]]
            require(lines[start]==axis+"\n","axis")
            a,j=visit(t[1],start+1,bits+"0")
            b,k=visit(t[2],j,bits+"1")
            require(k==end,"truncation")
            raw=f'("{axis}\\n" ++ (raw{a} ++ raw{b}))'
            val=f".{t[0]} cell{a} cell{b}"
            term=f"Input.Parts.{t[0]} parse{a} parse{b}"
            joins.append(Part(tag,raw,val,term,depth))
        return tag,end
    root,end=visit(typed_disk.parse(text),0,"")
    require(end==len(lines) and len(joins)+1==len(blocks),"binary tree")
    return blocks,joins,root


def unit(deps,items,suffix="",extra=()):
    imports="".join("import CQC."+n+"\n" for n in deps)
    reports=[f"parse{it.symbol}" for it in items if "rfl" in it.proof]+list(extra)
    require(reports and len(reports)==len(set(reports)),"declarations")
    header=f"""
noncomputable section
namespace {NS}
open CQC.Cover.Vertical.Arithmetic Sweep
set_option maxRecDepth 524288
set_option maxHeartbeats 1600000000

"""
    closing="\nend "+NS+"\n"+"".join("#print axioms "+NS+"."+n+"\n" for n in reports)
    return imports+header+"\n".join(it.print_def() for it in items)+suffix+closing


def units(i,ds,bound=960,group=5):
    require(i<992 and set(ds)=={0,1} and group>0,"two directions")
    root=f"ProofDisk{i:04d}Part"
    used=[]
    pieces=[]
    joins=[]
    roots=[]
    flags=[]
    texts=[]
    for d,letter in [(1,"B"),(0,"F")]:
        tight,text=ds[d]
        blocks,links,id0=components(text,f"{i}{letter}",bound)
        pieces.extend(blocks)
        joins.extend(links)
        roots.append(id0)
        flags.append(str(tight).lower())
        texts.append(text)
    for pos in range(0,len(pieces),group):
        name=root+str(42000+len(used))
        yield name,unit(["ReadChunks"],pieces[pos:pos+group])
        used.append(name)
    back,front=roots
    b,f=flags
    require(len(used)<8000 and len(pieces)==len(joins)+2,"module count")
    suffix=f"""
noncomputable def value{i} : Pair :=
  (({b},some cell{back}), some ({f},some cell{front}))

noncomputable def back{i} := (directions {i}).back.text
noncomputable def front{i} :=
  ((directions {i}).front.map (fun d => d.text)).getD ""

theorem backText{i} : back{i} = raw{back} := by decide +kernel
theorem frontText{i} : front{i} = raw{front} := by decide +kernel

theorem reading{i} : decode (directions {i}) = value{i} := by
  have e : decode (directions {i}) =
      (({b},Input.read back{i}),some ({f},Input.read front{i})) := rfl
  rw [e,backText{i},frontText{i},Input.Parts.whole parse{back},
    Input.Parts.whole parse{front}]
  rfl
"""
    yield root+"40000",unit(used,joins,suffix,[f"backText{i}",f"frontText{i}",f"reading{i}"])
