import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spectra and Hilbert--Schmidt estimates for recovery from a cut.
The matrix decompositions, channel properties and certified moment
bounds enter as hypotheses. -/

namespace Q733.Recovery
open Finset
noncomputable section
variable {ι : Type*}
set_option maxHeartbeats 600000

theorem variance (S : Finset ι) (x : ι → ℝ) (n : ℤ)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1) :
    ((∑ i ∈ S, x i) - n) * (1 - ((∑ i ∈ S, x i) - n)) ≤
        ∑ i ∈ S, x i * (1 - x i) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    simp only [sum_empty]
    rcases le_or_gt 0 n with hn|hn
    · have a : (0:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [a, sq_nonneg (n : ℝ)]
    · have a : (n:ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hn)
      nlinarith only [a, sq_nonneg ((n : ℝ) + 1)]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    by_cases h : (n:ℝ) ≤ ∑ i ∈ s, x i
    · linarith only [ih n, mul_nonneg (lo a) (sub_nonneg.mpr h)]
    · have r := ih (n-1)
      simp only [Int.cast_sub, Int.cast_one] at r
      linarith only [r, mul_nonneg (sub_nonneg.mpr (hi a)) (sub_nonneg.mpr (le_of_not_ge h))]

theorem spectral_bound (S : Finset ι) (x : ι → ℝ) (n : ℤ) (r : ℝ)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1)
    (mass : ∑ i ∈ S, x i = n + r) :
    ∑ i ∈ S, (x i)^2 ≤ n + r^2 := by
  have v := variance S x n lo hi
  simp only [mul_sub, mul_one, ← sq, sum_sub_distrib, mass] at v
  linarith only [v]

theorem response (S : Finset ι) (x y : ι → ℝ) (f c d z : ℝ)
    (score : f - c = ∑ i ∈ S, x i * y i)
    (signal : ∑ i ∈ S, (x i)^2 = d)
    (cost : ∑ i ∈ S, (y i)^2 ≤ z) :
    (f - c)^2 ≤ d * z := by
  rw [score, ← signal]
  exact (sum_mul_sq_le_sq_mul_sq S x y).trans
    (mul_le_mul_of_nonneg_left cost (sum_nonneg fun _ _ => sq_nonneg _))

theorem triple_qubit (f d : ℝ) (h : d < 245/100)
    (score : (f-1/4)^2 ≤ d/16 * 3) : f < 928/1000 := by
  by_contra! hu
  nlinarith only [hu,h,score,sq_nonneg (f-928/1000)]

theorem triple_qutrit (f d p q : ℝ)
    (split : 2*d = 1+3*q-2*p) (h : 3*q-2*p < 382/100)
    (score : (f-1/9)^2 ≤ d/24 * (1487/1000)) : f < 498/1000 := by
  by_contra! hu
  nlinarith only [hu,h,split,score,sq_nonneg (f-498/1000)]

theorem four_qutrit (f d p q : ℝ)
    (split : d = 5+6*p-q) (h : 6*p-q < 2180/1000)
    (score : (f-1/9)^2 ≤ d/48 * (122/27)) : f < 934/1000 := by
  by_contra! hu
  nlinarith only [hu,h,split,score,sq_nonneg (f-934/1000)]

theorem pure_triple_qutrit (f d p q : ℝ)
    (split : 2*d = 1+3*q-2*p) (h : 3*q-2*p < 281/100)
    (score : (f-1/9)^2 ≤ d/24 * (1487/1000)) : f < 455/1000 := by
  by_contra! hu
  nlinarith only [hu,h,split,score,sq_nonneg (f-455/1000)]

theorem pure_four_qutrit (f d p q : ℝ)
    (split : d = 5+6*p-q) (h : 6*p-q < 1230/1000)
    (score : (f-1/9)^2 ≤ d/48 * (122/27)) : f < 877/1000 := by
  by_contra! hu
  nlinarith only [hu,h,split,score,sq_nonneg (f-877/1000)]

theorem pair_gap (S : Finset ι) (x : ι → ℝ)
    (n : S.card = 189)
    (h : 62/100 < ∑ i ∈ S, (x i)^2) : ∃ i ∈ S, (114/1000)^2 < (2*x i)^2 := by
  by_contra! hu
  have bound : ∑ i ∈ S, (x i)^2 ≤ ∑ _i ∈ S, ((114/1000:ℝ)^2/4) := by
    refine sum_le_sum fun i hi => ?_
    linarith only [hu i hi]
  rw [sum_const, n, nsmul_eq_mul] at bound
  norm_num at bound
  linarith only [h,bound]

end
end Q733.Recovery
