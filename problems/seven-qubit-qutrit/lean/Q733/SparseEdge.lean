import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The six-site distance calculation after discarding the coordinate
on which the two chosen strings disagree. -/
namespace Q733.SparseEdge
noncomputable section
open Finset
set_option maxHeartbeats 1000000

def witness (d : ℝ) : ℝ := (d-3)*(d-4)

theorem point (d : ℝ) :
    witness d = d*(d-1) - 6*d + 12 := by unfold witness; ring

theorem expected {ι : Type*} [Fintype ι] (p d : ι → ℝ)
    (h₀ : ∑ i, p i = 1) (h₁ : ∑ i, p i * d i = 3)
    (h₂ : ∑ i, p i * (d i*(d i-1)) = 15/2) :
    ∑ i, p i * witness (d i) = 3/2 := by
  have e (i : ι) : p i * witness (d i) =
      p i * (d i*(d i-1)) - 6 * (p i*d i) + 12 * p i := by
    rw [point]
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h₀, h₁, h₂]
  norm_num

theorem only_edge {ι : Type*} [Fintype ι] [DecidableEq ι] (p d : ι → ℝ)
    (a b : ι) (ab : a ≠ b) (ha : d a=0) (hb : d b=0)
    (rest : ∀ i, i ≠ a → i ≠ b → d i=3 ∨ d i=4) :
    ∑ i, p i * witness (d i) = 12 * (p a + p b) := by
  have e (i : ι) : p i * witness (d i) =
      (if a = i then 12*p a else 0) + (if b = i then 12*p b else 0) := by
    by_cases x : i=a
    · subst i
      simp [witness, ha, Ne.symm ab]
      ring
    by_cases y : i=b
    · subst i
      simp [witness, hb, ab]
      ring
    rcases rest i x y with e|e <;> simp [witness, e, Ne.symm x, Ne.symm y]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [mul_add]

theorem forced_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (p d : ι → ℝ)
    (h₀ : ∑ i, p i = 1) (h₁ : ∑ i, p i * d i = 3)
    (h₂ : ∑ i, p i * (d i*(d i-1)) = 15/2)
    (a b : ι) (ab : a ≠ b) (ha : d a=0) (hb : d b=0)
    (rest : ∀ i, i ≠ a → i ≠ b → d i=3 ∨ d i=4) :
    p a+p b = 1/8 := by
  have u := expected p d h₀ h₁ h₂
  rw [only_edge p d a b ab ha hb rest] at u
  linarith

end
end Q733.SparseEdge
