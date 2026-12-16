import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite deterministic estimates for the transition and spectral argument.
The measure-theoretic Gaussian and Wilson estimates are separate inputs.
-/

namespace SharpInterface

open Finset
open scoped BigOperators

variable {I : Type*}

/-- Pair energy inequality underlying the root calibration. -/
theorem root_action (s : Finset I) (x u : I → ℝ) :
    ∑ i ∈ s, 2 * x i * u i ≤
      ∑ i ∈ s, ((x i)^2 / 2 + 2 * (u i)^2) := by
  apply sum_le_sum
  intro i _
  linarith only [sq_nonneg (x i - 2*u i)]

/-- The center dependence is minimized at a nearest nonidentity center. -/
theorem adjacent_price (q k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ q-1) :
    q-1 ≤ k*(q-k) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]

theorem price_excess (q j k : ℝ) :
    j*(q-j)+k*(q-k)-(j+k)*(q-(j+k)) = 2*j*k := by ring

theorem price_wrap (q j k : ℝ) :
    j*(q-j)+k*(q-k)-(j+k-q)*(q-(j+k-q)) = 2*(q-j)*(q-k) := by ring

theorem angular_sum (s : Finset I) (x : I → ℝ) (z : ∑ i ∈ s, x i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
        2 * (s.card : ℝ) * ∑ i ∈ s, (x i)^2 := by
  have aux (i : I) :
      (∑ j ∈ s, (x i - x j)^2) =
        (s.card : ℝ) * (x i)^2 + ∑ j ∈ s, (x j)^2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, z, mul_zero, sub_zero,
      sum_const, nsmul_eq_mul]
  simp_rw [aux]
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

/-- Costs incurred once in a binary split are summed, not multiplied. -/
theorem segment_merge (a b e₁ e₂ e : ℝ)
    (h : e ≤ e₁ + e₂ + a*b) :
    e ≤ e₁ + e₂ + (a^2+b^2)/2 := by
  linarith only [h,sq_nonneg (a-b)]

theorem symmetric_linearization (a b t err : ℝ)
    (ha : |t-a| ≤ err) (hb : |t-b| ≤ err) :
    |t-(a+b)/2| ≤ err ∧ |a-b| ≤ 2*err := by
  rw [abs_le] at ha hb
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem endpoint_square (b t d a c : ℝ) (hb : 0 < b) :
    -(b/2)*d^2 + (t/2)*(a+c)*d ≤
      -(b/2)*(d - (t/(2*b))*(a+c))^2 + t^2*(a^2+c^2)/(4*b) := by
  rw [← sub_nonneg]
  have eqn : -(b/2)*(d - (t/(2*b))*(a+c))^2 + t^2*(a^2+c^2)/(4*b) -
      (-(b/2)*d^2 + (t/2)*(a+c)*d) = (t*(a-c))^2/(8*b) := by
    field_simp
    ring
  rw [eqn]
  positivity

theorem weight_slack (η : ℝ) (h' : η ≤ 1) :
    (1+η)*(1-η)^2 ≤ 1-η := by
  linarith only [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h')]

/-- The two outside ends of every internal cut pay for a long duration. -/
theorem all_durations (j u c : ℝ) (hj : 1 ≤ j) (hu : u ≤ 2*c) :
    j*u - 2*(j-1)*c ≤ u := by
  linarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hu)]

theorem clock (b R : ℝ) (hb : 0 < b) (hr : 0 < R) :
    (b*R)/R^3 = b/R^2 ∧ (b^2/R)/(b*R) = b/R^2 := by
  constructor <;> field_simp <;> ring

/-- The weighted mass of selected pairs is bounded by the full real-part
deficit. K includes the positive kernel and the two moduli. -/
theorem charged_deficit (S T : Finset I) (h : S ⊆ T)
    (K cosine : I → ℝ) (c : ℝ)
    (positive : ∀ i ∈ T, 0 ≤ K i)
    (bounded : ∀ i ∈ T, cosine i ≤ 1)
    (separated : ∀ i ∈ S, cosine i ≤ 1-c) :
    c * ∑ i ∈ S, K i ≤
      (∑ i ∈ T, K i) - ∑ i ∈ T, K i * cosine i := by
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, (K i - K i * cosine i) := by
      apply sum_le_sum
      intro i hi
      linarith only [mul_le_mul_of_nonneg_left (separated i hi) (positive i (h hi))]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg h
      intro i hi _
      linarith only [mul_le_mul_of_nonneg_left (bounded i hi) (positive i hi)]

theorem finite_correction :
    ((2:ℝ)/15) * (1/6 + 2/30)/(1/6) = 14/75 := by norm_num

end SharpInterface

#print axioms SharpInterface.root_action
#print axioms SharpInterface.adjacent_price
#print axioms SharpInterface.price_excess
#print axioms SharpInterface.price_wrap
#print axioms SharpInterface.angular_sum
#print axioms SharpInterface.segment_merge
#print axioms SharpInterface.symmetric_linearization
#print axioms SharpInterface.endpoint_square
#print axioms SharpInterface.weight_slack
#print axioms SharpInterface.all_durations
#print axioms SharpInterface.clock
#print axioms SharpInterface.charged_deficit
#print axioms SharpInterface.finite_correction
