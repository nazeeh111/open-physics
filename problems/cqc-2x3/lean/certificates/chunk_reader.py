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
    tail=992<=i<1272
    require((tail and set(ds)=={1} or 0<=i<992 and set(ds)=={0,1}) and group>0,"directions")
    root=f"ProofDisk{i:04d}Part"
    used=[]
    pieces=[]
    joins=[]
    roots=[]
    flags=[]
    texts=[]
    for d,letter in ([(1,"B")] if tail else [(1,"B"),(0,"F")]):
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
    back,front=(roots[0],None) if tail else roots
    b,f=(flags[0],None) if tail else flags
    require(len(used)<1000 and len(pieces)==len(joins)+len(ds),"module count")
    other="none" if tail else f"some ({f},some cell{front})"
    # Build the trees without evaluating the whole tape. The second
    # representation appends the chunks from the right. The reassociation
    # lemma visits neither individual characters nor ticket fields.
    definitions=f"""
noncomputable def value{i} : Pair :=
  (({b},some cell{back}), {other})

noncomputable def back{i} := (directions {i}).back.text
noncomputable def front{i} :=
  ((directions {i}).front.map (fun d => d.text)).getD ""

private theorem joinTape{i} {{a b : String}} {{u v : String → String}}
    (ha : ∀ t, a ++ t = u t) (hb : ∀ t, b ++ t = v t)
    (h t : String) : (h ++ (a ++ b)) ++ t = h ++ u (v t) := by
  rw [String.append_assoc, String.append_assoc, hb, ha]

"""
    known=set()
    roots_by_name={}
    for item in pieces:
        tag=item.symbol
        definitions+=f"""noncomputable def tape{tag} (t : String) := raw{tag} ++ t
private theorem flat{tag} (t : String) : raw{tag} ++ t = tape{tag} t := rfl

"""
        known.add(tag)
        roots_by_name[tag]=json.loads(item.code)
    for item in joins:
        tag=item.symbol
        axis,_,left,_,right=item.code.split()
        axis=axis[1:]
        left=left[4:]
        right=right[3:-2]
        require(left in known and right in known and tag not in known,tag)
        definitions+=f"""noncomputable def tape{tag} (t : String) :=
  {axis} ++ tape{left} (tape{right} t)
private theorem flat{tag} : ∀ t, raw{tag} ++ t = tape{tag} t :=
  joinTape{i} (a := raw{left}) (b := raw{right})
    (u := tape{left}) (v := tape{right}) flat{left} flat{right} {axis}

"""
        known.add(tag)
        roots_by_name[tag]=json.loads(axis)+roots_by_name[left]+roots_by_name[right]
    require([roots_by_name[rt] for rt in roots]==texts,"exact frame strings")
    for tag in roots:
        definitions+=f"""theorem assembled{tag} : raw{tag} = tape{tag} "" :=
  (String.append_empty _).symm.trans (flat{tag} "")

"""
    joins_module=root+"43000"
    reports=[f"parse{rt}" for rt in roots]+[f"assembled{rt}" for rt in roots]
    yield joins_module,unit(used,joins,definitions,reports)
    readings=[]
    for index,(direction,tag) in enumerate([("back",back),("front",front)]):
        if tag is None:
            continue
        name=root+str(43001+index)
        readings.append(name)
        suffix=f"""
theorem {direction}Text{i} : {direction}{i} = raw{tag} := by
  rw [assembled{tag}]
  rfl
"""
        yield name,unit([joins_module],[],suffix,[f"{direction}Text{i}"])
    suffix=f"""
theorem reading{i} : decode (directions {i}) = value{i} := by
  have e : decode (directions {i}) =
      (({b},Input.read back{i}),some ({f},Input.read front{i})) := rfl
  rw [e,backText{i},frontText{i},Input.Parts.whole parse{back},
    Input.Parts.whole parse{front}]
  rfl
"""
    if tail:
        suffix=f"""
theorem reading{i} : decode (directions {i}) = value{i} := by
  have e : decode (directions {i}) = (({b},Input.read back{i}),none) := rfl
  rw [e,backText{i},Input.Parts.whole parse{back}]
  rfl
"""
    yield root+"40000",unit(readings,[],suffix,[f"reading{i}"])
