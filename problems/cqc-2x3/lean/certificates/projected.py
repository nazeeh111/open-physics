"""Emit exact integer statements about the projection of the 327 boxes.

The doubled area subtracts the part below the line z = x. Native Nat
subtraction gives the positive part at zero, including equal endpoints.
"""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import matrix_table
import sector_archive
from record_replay import require


def run(rows, ids):
    labels=[]
    for i in ids:
        l,r,b,t=rows[i][1]["box"]
        labels.append(f"⟨{l}, {r}, {b}, {t}⟩")
    boxes=",\n   ".join(labels)
    names=",".join(map(str,ids))
    return """import CQC.RowIntervals

/-!
Measure the part of each rectangular enclosure with x ≤ z.
Coordinates are integers in units of 10⁻⁸. The number computed below
is twice the area in integer units, so diagonal cuts need no rounding.
The real-variable argument is given in the accompanying paper.
-/
namespace CQC.Cover.Boxes.Recorded.Concrete.Projected
set_option maxRecDepth 131072
set_option maxHeartbeats 300000000

structure Box where
  l : ℕ
  r : ℕ
  b : ℕ
  t : ℕ
  deriving DecidableEq

def window (i : Address) : Box :=
  let q := (Index.entry i).region
  ⟨q.left,q.right,q.low,q.high⟩

def valid (p : Box) : Bool :=
  decide (p.l < p.r ∧ p.b < p.t ∧ p.r^2+p.t^2 < 100000000^2)

def separate (p q : Box) : Bool :=
  decide (p.r ≤ q.l ∨ q.r ≤ p.l ∨ p.t ≤ q.b ∨ q.t ≤ p.b)

def twice (p : Box) : ℕ :=
  2*(p.r-p.l)*(p.t-p.b) + (p.l-p.b)^2 + (p.r-p.t)^2 -
    ((p.r-p.b)^2 + (p.l-p.t)^2)

"""+f"""def ids : List Address := [{names}]

def windows : List Box :=
  [{boxes}]

"""+"""theorem actual : ids.map window = windows := by decide +kernel

theorem inside : ∀ p ∈ windows, valid p = true := by decide +kernel

theorem disjoint : windows.Pairwise (fun p q => separate p q = true) := by
  decide +kernel

theorem crossing : (ids.filter fun i => decide ((window i).b < (window i).r)) =
    [1746,1747,1750,1751] := by decide +kernel

theorem total : (windows.map twice).sum = 1965348659985753 := by decide +kernel

theorem quarter : 22 * 100000000^2 < 112 * (windows.map twice).sum := by
  rw [total]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Projected
"""+ "".join("#print axioms CQC.Cover.Boxes.Recorded.Concrete.Projected."+n+"\n"
            for n in ("actual","inside","disjoint","crossing","total","quarter"))


if __name__=="__main__":
    d=Path(sys.argv[1])
    rows=matrix_table.load(d/"plans",d/"CQC")
    ids=sector_archive.inspect_rows(None)[0]
    body=run(rows,ids)
    if len(sys.argv)>2:
        with Path(sys.argv[2]).open("x") as f:f.write(body)
    else:
        require((HERE/"CQC/Projected.lean").read_text()==body,"area source mismatch")
