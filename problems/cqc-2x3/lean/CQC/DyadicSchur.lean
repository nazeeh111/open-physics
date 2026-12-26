import CQC.RotationGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A Schur elimination in arbitrary order. The next matrix is
defined on the same index type. Its pivot row and column vanish
identically, so the proof needs no reindexing or inverse matrix. -/
noncomputable section
namespace CQC.Cover.Elimination
open Finset

variable {ι : Type} [DecidableEq ι]
abbrev Form (ι : Type) := ι → ι → ℝ

def Symmetric (A : Form ι) := ∀ i j, A i j = A j i

def value (s : Finset ι) (A : Form ι) (v : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, A i j*v i*v j

def Nonnegative (s : Finset ι) (A : Form ι) := ∀ v, 0 ≤ value s A v

def residual (A : Form ι) (p i j : ι) := A i j - A i p / A p p * A j p

variable {A : Form ι} {p : ι}

omit [DecidableEq ι] in
theorem Symmetric.residual (h : Symmetric A) (p : ι) : Symmetric (Elimination.residual A p) := by
  intro i j
  rw [Elimination.residual,Elimination.residual,h i j]
  ring

omit [DecidableEq ι] in
theorem row_zero (h : Symmetric A) (hp : 0 < A p p) (i : ι) :
    residual A p p i = 0 := by
  rw [residual,div_self hp.ne',one_mul,h p i,sub_self]

omit [DecidableEq ι] in
theorem value_split (s : Finset ι) (A : Form ι) (p : ι) (v : ι → ℝ) :
    value s A v - value s (residual A p) v = (∑ i ∈ s, A i p*v i)^2/A p p := by
  rw [value,value,← sum_sub_distrib,sq,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [residual]
  ring

theorem ignore_pivot (s : Finset ι) (v : ι → ℝ) (hs : Symmetric A) (hp : 0 < A p p) :
    value (insert p s) (residual A p) v = value s (residual A p) v := by
  by_cases h : p ∈ s
  · rw [insert_eq_of_mem h]
  have hz (i : ι) : residual A p i p = 0 := by
    rw [hs.residual p i p,row_zero hs hp]
  rw [value,value,sum_insert h]
  simp only [row_zero hs hp,zero_mul,sum_const_zero,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_insert h,hz,zero_mul,zero_mul,zero_add]

theorem step {s : Finset ι} (hs : Symmetric A) (hp : 0 < A p p)
    (ht : Nonnegative s (residual A p)) : Nonnegative (insert p s) A := by
  intro v
  have he := value_split (insert p s) A p v
  rw [ignore_pivot s v hs hp] at he
  have hv := div_nonneg (sq_nonneg (∑ i ∈ insert p s, A i p*v i)) hp.le
  exact (ht v).trans (sub_nonneg.mp (hv.trans_eq he.symm))

omit [DecidableEq ι] in
theorem full [Fintype ι] (h : Nonnegative univ A) (v : ι → ℝ) :
    0 ≤ CQC.Rotation.quadratic A v := h v

end CQC.Cover.Elimination
