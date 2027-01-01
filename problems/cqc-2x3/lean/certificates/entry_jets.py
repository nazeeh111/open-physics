"""Explicit intermediate jets for the first bounded entry.

The old verifier evaluated every matrix entry inside a single kernel
reduction. Here the suggested values are data. Fourteen equality proofs
identify all 98 entries, even the zero terms and the two triangles.
"""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import matrix_reference as ref
from record_replay import require

NS = "CQC.Cover.Boxes.Recorded.Concrete.Checked"
PREFIX = "ProofMatrix0000Part"


def jet(x):
    a,b,c,d,e,f,l,h = x.data
    return f"⟨⟨{a},{b},{c},0,{d},{e},{f},0,0,0⟩,⟨{l},{h}⟩⟩"


def literal(A):
    return "![\n    "+",\n    ".join("!["+", ".join(jet(A[i,j]) for j in range(7))+"]"
                                     for i in range(7))+"]"


def source(imports, body, theorem, ns=NS):
    return "".join("import CQC."+dep+"\n" for dep in imports)+f"""
noncomputable section
namespace {ns}
open CQC.Cover.Grid Fragments Output
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

{body}

end {ns}
#print axioms {ns}.{theorem}
"""


@lru_cache(maxsize=1)
def proposals():
    g = ref.matrix_guides
    data, labels = ref.rows(g.COVER, "B01", g.data_headers(g.COVER))
    unit = (0,ref.UNIT)
    n,d,_ = ref.read("B",labels,*data[0],unit,unit)[-1]
    return data[0][0],literal(n),literal(d)


def steps(entry):
    label, row, _, _ = entry
    box,n,d = proposals()
    require(label == "rB01_0001" and row["leaves"] == 1 and row["box"] == box, label)
    yield from leaf_proof(n,d,label,0,NS,PREFIX,PREFIX+"0","I.zeroOne","I.zeroOne",
                          ".leaf s","[]","")


def leaf_proof(n,d,label,index,ns,prefix,guard,a,b,pattern,turns,bits):
    body = f"""def datum0 := {label}.leaf {a} {b}
def witnessN : Table (Fin 7) := {n}
def witnessD : Table (Fin 7) := {d}

def plan0 : Enclose.Steps 5 9 :=
  let w := Enclose.Words.Archive.input {index}
  match Enclose.Words.cuts 5 9 w w.tree with
  | {pattern} => s
  | _ => ⟨0,0,0,0,fun _ _ => [],fun _ _ => []⟩

def system0 (a b : Table (Fin 7)) :=
  prepareB (fun i => ⟨datum0.p i⟩) ⟨datum0.x⟩ ⟨datum0.z⟩
    (curveD datum0.x plan0.nx) (curveE datum0.x plan0.nx)
    (curveD datum0.z plan0.nz) (curveE datum0.z plan0.nz)
    (fun i j => ⟨a i j⟩) (fun i j => ⟨b i j⟩)

def low0 (a b : Table (Fin 7)) :=
  passes (fun i j => (leftB (system0 a b) i j).jet) plan0.low

def high0 (a b : Table (Fin 7)) :=
  passes (fun i j => (rightB (system0 a b) i j).jet) plan0.high

theorem shape0 :
    (let w := Enclose.Words.Archive.input 0
     Enclose.Words.cuts 5 9 w w.tree) = .leaf plan0 := by rfl"""
    if index != 0:
        body = body.split("theorem shape0")[0]+f"""theorem shape0 :
    plan0.nx = (Enclose.Words.Archive.input {index}).nx := by rfl"""
    base = prefix+"10"
    yield base, source(["SplitBlocks"],body,"shape0",ns)
    imports=[guard]
    for j,side in enumerate(["low","high"]):
        name=prefix+str(11+j)
        imports.append(name)
        thm=side+"0Pass"
        yield name,source([base], f"""theorem {thm} : {side}0 witnessN witnessD = true := by
  decide +kernel""",thm,ns)
    eqs = []
    for which,flag,offset in [("N","false",20),("D","true",30)]:
        expr = f"active {label} datum0 {flag}"
        cases = []
        for i in range(7):
            name=prefix+str(offset+i)
            imports.append(name)
            thm=f"check{which}0row{i}"
            cases.append(f"  · exact {thm} j")
            yield name,source([base],f"""theorem {thm} : ∀ j : Fin 7,
    {expr} {i} j = witness{which} {i} j := by
  decide +kernel""",thm,ns)
        eqs.append(f"""theorem same{which}0 : {expr} = witness{which} := by
  funext i j
  fin_cases i
"""+"\n".join(cases))
    final = "\n\n".join(eqs)+"""

theorem matrix0 : MatrixExecution.run (0 : Address) = true := by
  apply of_blocks (0 : Address) rfl
  apply Test.join _ [] matrix0at0
  change (low0 (active rB01_0001 datum0 false) (active rB01_0001 datum0 true) &&
    high0 (active rB01_0001 datum0 false) (active rB01_0001 datum0 true)) = true
  rw [sameN0, sameD0]
  exact Bool.and_eq_true_iff.mpr ⟨low0Pass, high0Pass⟩"""
    if index == 0:
        yield "ProofMatrix0000",source(imports,final,"matrix0")
    else:
        header = f"""theorem leaf0 : (blocks {label} (Enclose.Words.Archive.input {index})).checked {turns} := by
  apply Test.join _ {turns} matrix{index}at{bits}0
"""
        final = final.split("theorem matrix0")[0]+header+"  change "+final.split("  change ")[1]
        yield prefix+"99",source(imports,final.replace("rB01_0001",label),"leaf0",ns)


def restore_guard(out):
    """Reuse the guard of record zero already checked on the same archive."""
    import kernel_library
    name = "ProofMatrix0000Part0"
    obj = (out.parent/"export"/"CQC"/(name+".olean")).resolve()
    src = obj.with_suffix(".lean")
    require(kernel_library.digest(obj) == "69b8b69dfd8660cf86b2ebe24273e8bfadcf26235a1553626d72e8a814c06e0d", "guard object")
    require(kernel_library.digest(src) == "9f8fe7cc48fc61257e1c5c0580a10409af8301c3bbc3c96a1a7ecf0b155d9079", "guard source")
    (out/"CQC"/obj.name).symlink_to(obj)
    return {name: dict(source=src.read_text(), artifact=kernel_library.digest(obj))}
