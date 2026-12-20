import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic

/-! A weighted squared-remainder test for finite lists of entries. The
certificate supplies the entries, the trace and the inequalities. -/

namespace Q733.FourCopies
noncomputable section
open Finset
variable {ι : Type*}

theorem residual (S : Finset ι) (x n b : ι → ℝ) (L : ℝ)
    (pos : ∀ i ∈ S, 0 < n i)
    (norm : ∑ i ∈ S, n i * (x i)^2 ≤ 1/81)
    (err : ∑ i ∈ S, (b i)^2 / n i < 81 * L^2) :
    162 * L * ∑ i ∈ S, b i * x i < 162 * L^2 := by
  have term (i : ι) (hi : i ∈ S) :
      162 * L * (b i * x i) ≤
          (b i)^2 / n i + (81 * L)^2 * (n i * (x i)^2) := by
    have hp := pos i hi
    rw [← sub_le_iff_le_add, le_div_iff₀ hp]
    nlinarith only [sq_nonneg (b i - 81 * L * n i * x i)]
  have h := sum_le_sum term
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have step := mul_le_mul_of_nonneg_left norm (sq_nonneg (81 * L))
  linarith only [h, step, err]

theorem exclusion (S : Finset ι) (x n a t : ι → ℝ) (L : ℝ)
    (pos : ∀ i ∈ S, 0 < n i) (hL : 0 < L)
    (trace : ∑ i ∈ S, t i * x i = 1)
    (norm : ∑ i ∈ S, n i * (x i)^2 ≤ 1/81)
    (forms : 0 ≤ ∑ i ∈ S, a i * x i)
    (err : ∑ i ∈ S, (a i + L * t i)^2 / n i < 81 * L^2) : False := by
  have h := residual S x n (fun i => a i + L * t i) L pos norm err
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, trace, mul_one] at h
  have step := mul_nonneg hL.le forms
  linarith only [h, step]

end
end Q733.FourCopies
