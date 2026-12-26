import CQC.DyadicInterval
import CQC.DyadicSchur

/-! Kernel-verifiable interval pivots. The order, and the choice of
which factor to divide first in a symmetric entry, may be proposed
externally. Every diagonal test is strict. -/
namespace CQC.Cover.Elimination
open CQC.Cover.Grid Finset

abbrev Enclosure (ι : Type) := ι → ι → I

structure Pivot (ι : Type) where
  key : ι
  reverse : ι → ι → Bool

variable {ι : Type}

def difference (u v w z : I) (flip : Bool) :=
  if flip then u - w/z*v else u - v/z*w

def reduce (M : Enclosure ι) (p : Pivot ι) : Enclosure ι :=
  fun i j => difference (M i j) (M i p.key) (M j p.key) (M p.key p.key) (p.reverse i j)

def check (M : Enclosure ι) : List (Pivot ι) → Bool
  | [] => true
  | p :: l => decide (0 < (M p.key p.key).lo) && check (reduce M p) l

def Covers (M : Enclosure ι) (A : Form ι) := ∀ i j, (M i j).Has (A i j)

variable {A : Form ι} {M : Enclosure ι}

theorem diff_ok {u v w z : I} {a b c d : ℝ}
    (h₀ : u.Has a) (h₁ : v.Has b) (h₂ : w.Has c) (h₃ : z.Has d)
    (hz : 0 < z.lo) (f : Bool) : (difference u v w z f).Has (a-b/d*c) := by
  cases f
  · exact h₀.sub ((h₁.div h₃ hz).mul h₂)
  rw [show a-b/d*c = a-c/d*b by ring]
  exact h₀.sub ((h₂.div h₃ hz).mul h₁)

theorem Covers.reduce (h : Covers M A) (p : Pivot ι) (hp : 0 < (M p.key p.key).lo) :
    Covers (Elimination.reduce M p) (residual A p.key) :=
  fun i j => diff_ok (h i j) (h i p.key) (h j p.key) (h p.key p.key) hp _

variable [DecidableEq ι]

def indices (l : List (Pivot ι)) := (l.map Pivot.key).toFinset

theorem verified (l : List (Pivot ι)) (hs : Symmetric A) (h : Covers M A)
    (q : check M l = true) : Nonnegative (indices l) A := by
  induction l generalizing M A with
  | nil => intro v; simp [value,indices]
  | cons p l ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at q
    have hp := (val_pos q.1).trans_le (h p.key p.key).1
    have he := ih (hs.residual p.key) (h.reduce p q.1) q.2
    rw [show indices (p :: l) = insert p.key (indices l) by simp [indices]]
    exact step hs hp he

theorem all_entries [Fintype ι] (l : List (Pivot ι)) (hs : Symmetric A)
    (h : Covers M A) (order : indices l = univ) (q : check M l = true) (v : ι → ℝ) :
    0 ≤ CQC.Rotation.quadratic A v := by
  have hi := verified l hs h q
  rw [order] at hi
  exact full hi v

end CQC.Cover.Elimination
