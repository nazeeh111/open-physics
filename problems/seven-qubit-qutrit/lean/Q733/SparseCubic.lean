import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local determinant contractions in two different conventions, and
the incidence equations on the pairs of seven sites. -/
namespace Q733.SparseCubic
noncomputable section
open Finset
set_option maxHeartbeats 1200000

def bit (x : Bool) : ℤ := if x then 1 else 0

def p (t x y z : Bool) : ℤ := if t == x then bit z - bit y else 0

def tensor (marked t x y z : Bool) : ℤ :=
  if marked then 2*p t z y x - p t x y z else p t x y z

def minority (marked t x y z : Bool) : ℤ :=
  if x == y && y == z then 0
  else if t == (if x == y then x else z) then
    (if t then -1 else 1) *
      (if x != t then (if marked then 2 else 0)
       else if y != t then -1 else if marked then -1 else 1)
  else 0

theorem local_identity (m t x y z : Bool) :
    tensor m t x y z = minority m t x y z := by
  cases m <;> cases t <;> cases x <;> cases y <;> cases z <;> decide

theorem exchange (m t x y z : Bool) :
    tensor m t x z y = (if m then 1 else -1)*tensor m t x y z := by
  cases m <;> cases t <;> cases x <;> cases y <;> cases z <;> decide

theorem product_identity (m t x y z : Fin 7 → Bool) :
    (∏ i, tensor (m i) (t i) (x i) (y i) (z i)) =
    ∏ i, minority (m i) (t i) (x i) (y i) (z i) := by
  apply Finset.prod_congr rfl
  intro i _
  exact local_identity _ _ _ _ _

def incident (W : Fin 7 → Fin 7 → ℂ) (i : Fin 7) :=
  ∑ j ∈ univ.erase i, W i j

theorem incident_sum (W : Fin 7 → Fin 7 → ℂ) (w : Fin 7 → ℂ)
    (eq : ∀ i j, i ≠ j → W i j = w i + w j)
    (s : ∑ i, w i = 0) (i : Fin 7) : incident W i = 5*w i := by
  have l : incident W i = ∑ j ∈ univ.erase i, (w i + w j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact eq i j (Ne.symm (mem_erase.mp hj).1)
  rw [l, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have c : (univ.erase i).card = 6 := by
    rw [card_erase_of_mem (mem_univ i)]
    simp
  have h := sum_erase_add _ w (mem_univ i)
  rw [s] at h
  rw [c]
  linear_combination h

theorem all_pairs (W : Fin 7 → Fin 7 → ℂ) (w : Fin 7 → ℂ)
    (eq : ∀ i j, i ≠ j → W i j = w i + w j)
    (s : ∑ i, w i = 0) (i j : Fin 7) (h : i ≠ j) :
    5*W i j = incident W i + incident W j := by
  rw [incident_sum W w eq s, incident_sum W w eq s, eq i j h]
  ring

theorem fit_triangle (a b c : ℂ) :
    (a+b)+(a+c)-(b+c) = 2*a := by ring

theorem common_factor (x y : ℂ) (e : x*y=0) (h : x ≠ 0) : y=0 :=
  (mul_eq_zero.mp e).resolve_left h

end
end Q733.SparseCubic
