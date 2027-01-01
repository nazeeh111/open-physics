import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite pairing argument for the dephasing ceiling. A member of s
represents one complementary pair of phase errors. The operational
constraints on the conditional Bell scores, the channel factorization and
the construction attaining the bound are justified in the paper.
-/
open Finset
namespace Dephasing

/-- Within each positive pair the two probabilities straddle the common
geometric mean. This statement also covers zero products. -/
theorem straddle {p q u : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p)
    (hu : 0 ≤ u) (h : p*q = u^2) : q ≤ u ∧ u ≤ p := by
  have hp := le_trans hq hpq
  constructor
  · by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hpq hq,
      mul_pos (sub_pos.mpr hh) (show 0 < q+u by linarith)]
  · by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_left hpq hp,
      mul_pos (sub_pos.mpr hh) (show 0 < u+p by linarith)]

/-- Conditional scores a,b obey a global half-mass constraint. They need
not obey a separate constraint inside any given pair. -/
theorem paired {ι : Type*} (s : Finset ι) (p q a b : ι → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ p i ∧ p i*q i = u^2)
    (hf : ∀ i ∈ s, a i ≤ 1 ∧ 0 ≤ b i)
    (hm : (∑ i ∈ s, (a i + b i)) ≤ (s.card : ℝ)) :
    (∑ i ∈ s, (p i*a i + q i*b i)) ≤ ∑ i ∈ s, p i := by
  calc
    _ ≤ ∑ i ∈ s, (p i + (u*(a i + b i) - u)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hq, hpq, heq⟩ := hp i hi
      obtain ⟨hqu, hup⟩ := straddle hq hpq hu heq
      obtain ⟨ha, hb⟩ := hf i hi
      nlinarith [mul_nonneg (sub_nonneg.mpr hup) (sub_nonneg.mpr ha),
        mul_le_mul_of_nonneg_right hqu hb]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hm hu]

/-- Probability of zero errors, one error, or half of two-error ties. -/
theorem four (x : ℝ) :
    ((1+x)/2)^4 + 4*((1-x)/2)*((1+x)/2)^3 +
      3*((1-x)/2)^2*((1+x)/2)^2 = 1/2 + (3*x-x^3)/4 := by
  ring

#print axioms straddle
#print axioms paired
#print axioms four
end Dephasing
