import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities in the proof of the winding-level bounds.
The kernel, reflection, contour probability and spectral inputs are
mathematical hypotheses of the respective steps.
-/

namespace CenterLevels

open Finset
open scoped BigOperators

variable {I : Type*}

/-- The endpoint-gradient shift uses the sum of both gradients. -/
theorem shift (b α g d : ℝ) (hb : 0 < b) :
    α / 2 * g * d - b / 2 * d ^ 2 =
      -(b / 2) * (d - (α / (2 * b)) * g) ^ 2 + α ^ 2 * g ^ 2 / (8 * b) := by
  field_simp
  ring

theorem power_budget (R x a M : ℝ) (hR : 0 < R) (hx : 0 < x) :
    let s := x / R^2
    (a*x*R) * (M / x^2) * (R*s^2+R^2*s) =
      a*M*s * (1+R^3/x) := by
  dsimp
  field_simp
  ring

/-- The chessboard maximizer cannot have a disagreement on the cut. -/
theorem cut_drop (left right total seam : ℕ)
    (h : left + right + 2 * seam = 2 * total)
    (hl : total ≤ left) (hr : total ≤ right) :
    seam = 0 := by
  omega

/-- The bottom membership variation after averaging the horizontal cuts. -/
theorem layer_average (a : Finset I) (size boundary : I → ℝ)
    (d h v b : ℝ) (hh : 0 ≤ h) (hs : 0 < (a.card : ℝ))
    (hs' : h ≤ a.card) (hb : 0 ≤ b)
    (change : ∀ i ∈ a, d ≤ size i + v)
    (layer : ∀ i ∈ a, size i ≤ h * boundary i)
    (total : ∑ i ∈ a, boundary i ≤ b) :
    d ≤ b + v := by
  have h1 : ∑ _i ∈ a, d ≤ ∑ i ∈ a, (h * boundary i + v) := by
    apply sum_le_sum
    intro i hi
    exact (change i hi).trans (add_le_add_right (layer i hi) _)
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add]
  exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left total hh |>.trans
    (mul_le_mul_of_nonneg_right hs' hb)) _)

theorem opposing_disks (gap ρ δ fraction : ℝ) (h : gap - 2*ρ ≤ δ + 2*fraction) :
    (gap - 2*ρ - δ)/2 ≤ fraction := by
  linarith

theorem column_distance (a b : ℝ) (h : a^2 + b^2 ≤ 1) :
    (a-1)^2 + b^2 ≤ 2*(1-a) := by
  linarith

/-- Finite spectral mass outside a specified transfer window. -/
theorem outside_weight (s t : Finset I) (p w : I → ℝ)
    (a err : ℝ) (sub : s ⊆ t)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hp : ∀ i ∈ t, p i ≤ 1)
    (away : ∀ i ∈ s, a ≤ 1 - p i)
    (deficit : ∑ i ∈ t, (1 - p i) * w i ≤ err) :
    a * ∑ i ∈ s, w i ≤ err := by
  rw [mul_sum]
  apply le_trans _ deficit
  calc
    _ ≤ ∑ i ∈ s, (1 - p i) * w i := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (away i hi) (hw i (sub hi))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro i hi _
      exact mul_nonneg (sub_nonneg.mpr (hp i hi)) (hw i hi)

/-- Cost of a mixed face, allowing repeated side variables. -/
theorem face (a b c : ℝ) :
    (a + 2*b + c)^2 ≤ 3*(a^2 + 4*b^2 + c^2) := by
  nlinarith [sq_nonneg (a-2*b), sq_nonneg (2*b-c), sq_nonneg (c-a)]

/-- A positive remainder and the failed kernel suffice. -/
theorem center_average (lam a p bad : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : p ≤ 1) (hb : bad ≤ 1/2)
    (bound : lam ≤ p - a*(p-bad)) :
    lam ≤ 1-a/2 := by
  linarith only [bound, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_left hb ha]

end CenterLevels

#print axioms CenterLevels.shift
#print axioms CenterLevels.power_budget
#print axioms CenterLevels.cut_drop
#print axioms CenterLevels.layer_average
#print axioms CenterLevels.opposing_disks
#print axioms CenterLevels.column_distance
#print axioms CenterLevels.outside_weight
#print axioms CenterLevels.face
#print axioms CenterLevels.center_average
