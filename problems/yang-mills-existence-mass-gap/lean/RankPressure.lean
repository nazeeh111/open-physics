import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities in "Thermal pressure from a uniform gap above
finitely many levels". The ordered moment extraction, thermodynamic
limits and model construction are in the paper. No finite check
asserts the uniform transfer condition for Wilson theory.
-/

namespace RankPressure
open Finset

/-- Low-level splitting is allowed. Here a is the total low mass
and b is the high mass at the earlier time. The sum may lie below g. -/
theorem cooling (a b c d g r : ℝ)
    (ha : a ≤ g) (hc : c ≤ a) (hd : d ≤ r * b) (hr : r ≤ 1) :
    c + d ≤ g + r * (a + b - g) := by
  nlinarith only [hc, hd, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ha)]

/-- Polynomial comparison on finite moment lists, with coefficients
of either sign and separate error constants for every degree. -/
theorem polynomial_comparison {ι : Type*} (s : Finset ι) (m : Finset ℕ)
    (z b : ι → ℝ) (c K : ℕ → ℝ) (ε : ℝ)
    (hb : ∀ i ∈ s, ∑ k ∈ m, c k * b i ^ k = 0)
    (hm : ∀ k ∈ m, |(∑ i ∈ s, z i ^ k) - ∑ i ∈ s, b i ^ k| ≤ K k * ε) :
    (∑ i ∈ s, ∑ k ∈ m, c k * z i ^ k) ≤
        (∑ k ∈ m, |c k| * K k) * ε := by
  have hzero : ∑ k ∈ m, c k * (∑ i ∈ s, b i ^ k) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero hb
  rw [sum_comm]
  simp only [← mul_sum]
  rw [← sub_zero (∑ k ∈ m, c k * ∑ i ∈ s, z i ^ k), ← hzero,
    ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sub, mul_assoc]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hm k hk) (abs_nonneg _)

/-- The root 1 is singled out, and the remaining factors are
indexed by the other distinct limiting roots. -/
theorem top_polynomial (B : Finset ℝ) (x : ℝ)
    (hx : 1 ≤ x) (hb : ∀ b ∈ B, b < 1) :
    0 < (∏ b ∈ B, (1 - b)^2) ∧
    (∏ b ∈ B, (1 - b)^2) * (x - 1)^2 ≤
      x * (x - 1)^2 * (∏ b ∈ B, (x - b)^2) := by
  constructor
  · exact prod_pos fun b h => pow_pos (sub_pos.mpr (hb b h)) _
  have hprod : (∏ b ∈ B, (1 - b)^2) ≤ (∏ b ∈ B, (x - b)^2) := by
    apply prod_le_prod (fun _ _ => sq_nonneg _)
    intro b h
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hb b h).le) (by linarith) 2
  have hmul : (x - 1)^2 ≤ x * (x - 1)^2 :=
    le_mul_of_one_le_left (sq_nonneg _) hx
  rw [mul_comm (∏ b ∈ B, (1 - b)^2)]
  exact mul_le_mul hmul hprod (prod_nonneg (fun _ _ => sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))

/-- Double roots control the square of the excess at each label. -/
theorem top_excess {ι : Type*} (s : Finset ι) (i : ι)
    (f : ι → ℝ) (x C M ε : ℝ) (hi : i ∈ s) (hf : ∀ j ∈ s, 0 ≤ f j)
    (hs : ∑ j ∈ s, f j ≤ M * ε) (hC : 0 < C)
    (ht : C * (x - 1)^2 ≤ f i) :
    (x - 1)^2 ≤ M * ε / C := by
  rw [le_div_iff₀ hC, mul_comm]
  exact ht.trans ((single_le_sum hf hi).trans hs)

end RankPressure

#print axioms RankPressure.cooling
#print axioms RankPressure.polynomial_comparison
#print axioms RankPressure.top_polynomial
#print axioms RankPressure.top_excess
