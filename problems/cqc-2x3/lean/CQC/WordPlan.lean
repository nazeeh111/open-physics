import CQC.MatrixWords
import CQC.BoundRoute

/-! A compact input to both matrix tests on a recorded entry.
The matrix sizes and the construction are selected by the entry.
Each row is converted to actual pivot coordinates. No property
of the input words is assumed in the soundness statement. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose.Words
open CQC.Cover.Grid Recorded

def pivots (n w : ℕ) : Order n :=
  fun i j => (keys n w i j).map fun k => ⟨k,fun _ _ => false⟩

def cuts (a b : ℕ) (p : Input) : Tree → Cuts (Steps a b)
  | .leaf l h => .leaf ⟨p.nx,p.nz,p.nw,p.nr,pivots a l,pivots b h⟩
  | .first l h => .first (cuts a b p l) (cuts a b p h)
  | .second l h => .second (cuts a b p l) (cuts a b p h)

def decode (k : Kind) (p : Input) : Recipe :=
  match k with
  | .bounded => .bounded (cuts 5 9 p p.tree)
  | .tail => .tail (cuts 4 6 p p.tree)
  | .unrestricted => .unrestricted (cuts 5 8 p p.tree)

def test (r : Entry) (p : Input) : Bool :=
  check r (decode r.kind p)

theorem sound {r : Entry} {p : Input} (hc : corners r = true)
    (h : test r p = true) : r.Throughout Entry.Matrices :=
  check_ok hc h

end CQC.Cover.Boxes.Enclose.Words
