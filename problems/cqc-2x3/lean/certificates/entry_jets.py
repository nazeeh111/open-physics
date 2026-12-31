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


def source(imports, body, theorem):
    return "".join("import CQC."+dep+"\n" for dep in imports)+f"""
noncomputable section
namespace {NS}
open CQC.Cover.Grid Fragments Output
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

{body}

end {NS}
#print axioms {NS}.{theorem}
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
    body = f"""def datum0 := rB01_0001.leaf I.zeroOne I.zeroOne
def witnessN : Table (Fin 7) := {n}
def witnessD : Table (Fin 7) := {d}

def plan0 : Enclose.Steps 5 9 :=
  let w := Enclose.Words.Archive.input 0
  match Enclose.Words.cuts 5 9 w w.tree with
  | .leaf s => s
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
    base = PREFIX+"10"
    yield base, source(["SplitBlocks"],body,"shape0")
    imports=[PREFIX+"0"]
    for j,side in enumerate(["low","high"]):
        name=PREFIX+str(11+j)
        imports.append(name)
        thm=side+"0Pass"
        yield name,source([base], f"""theorem {thm} : {side}0 witnessN witnessD = true := by
  decide +kernel""",thm)
    eqs = []
    for which,flag,offset in [("N","false",20),("D","true",30)]:
        a = f"active rB01_0001 datum0 {flag}"
        cases = []
        for i in range(7):
            name=PREFIX+str(offset+i)
            imports.append(name)
            thm=f"check{which}0row{i}"
            cases.append(f"  · exact {thm} j")
            yield name,source([base],f"""theorem {thm} : ∀ j : Fin 7,
    {a} {i} j = witness{which} {i} j := by
  decide +kernel""",thm)
        eqs.append(f"""theorem same{which}0 : {a} = witness{which} := by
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
    yield "ProofMatrix0000",source(imports,final,"matrix0")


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
