import CQC.CornerSchur
import CQC.TileEntry

/-! Layout for the four affine trials. The forward unrestricted
trial has a non-affine entry, so it is deliberately absent. -/
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner

inductive Mode
  | left
  | right
  | tail
  | reverse

namespace Mode

def offset : Mode → ℕ
  | .left => 6
  | .right => 30
  | .tail => 4
  | .reverse => 23

def height {K : Type} [CommRing K] (d : K) (p : ℕ → K) : Mode → K
  | .left => p 0
  | .tail => d
  | .right | .reverse => 2*d-p 0

def triangle {K : Type} (a b c d e f : K) : Three K :=
  ![![a,b,c],![b,d,e],![c,e,f]]

def diag {K : Type} (z d : K) : Mode → K
  | .tail => z
  | _ => d

def off {K : Type} (z e : K) : Mode → K
  | .tail | .reverse => z
  | _ => e

def read {K : Type} (r : Mode) (h z : K) (p : ℕ → K) : Data K :=
  let n := r.offset
  ⟨h, ![p n,p (n+1),p (n+2)], ![p (n+3),p (n+4),p (n+5)],
    triangle (p (n+6)) (p (n+7)) (p (n+8)) (p (n+9)) (p (n+10)) (p (n+11)),
    triangle (p (n+12)) (p (n+13)) (p (n+14)) (r.diag z (p (n+15)))
      (r.off z (p (n+16))) z⟩

def table {K : Type} [CommRing K] (r : Mode) (d : K) (p : ℕ → K) : Data K :=
  r.read (r.height d p) 0 p

theorem triangle_eq {K : Type} (a b c d e f : K) (i k : Fin 3) :
    triangle a b c d e f i k = triangle a b c d e f k i := by
  fin_cases i <;> fin_cases k <;> rfl

def four (p : ℕ → Bool) := p 0 && p 1 && p 2 && p 3

theorem each {p : ℕ → Bool} (h : four p = true) :
    ∀ i : ℕ, i < 4 → p i = true := by
  rw [four,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  intro i hi
  interval_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  exact h.2

end Mode

def sample (p n i : ℕ) := signedWord p (4*i+n)

def cornerCheck (k : Kind) (p n : ℕ) : Bool :=
  let f := sample p n
  let verify := fun r : Mode => both (r.table 100000000000 f)
  match k with
  | .bounded => verify .left && verify .right &&
      decide (0 ≤ f 2 ∧ 0 ≤ f 3 ∧ 0 ≤ f 4 ∧ 0 ≤ f 5)
  | .tail => verify .tail && decide (0 ≤ f 1 ∧ 0 ≤ f 2 ∧ 0 ≤ f 3)
  | .unrestricted => verify .reverse &&
      decide (0 < f 0 ∧ 0 ≤ f 3 ∧ 0 ≤ f 4 ∧ 0 ≤ f 6 ∧ 0 ≤ f 7)

def corners (r : Entry) := Mode.four (cornerCheck r.kind r.params)

end CQC.Cover.Boxes.Recorded
