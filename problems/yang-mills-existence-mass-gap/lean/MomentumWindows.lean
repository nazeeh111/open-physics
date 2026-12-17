import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite inequalities in Wilson transfer levels near the light cone.
These statements do not formalize the Wilson measure or analytic limits.
-/
namespace MomentumWindows

section Finite
variable {ι : Type*} (s : Finset ι)

/-- Cubic discrepancy between all chord lengths and the largest. -/
theorem chordDiscrepancy (d : ι → ℝ) (D m : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ d i) (hm : ∀ i ∈ s, d i ≤ m)
    (hs : ∑ i ∈ s, d i = D) (hD : m ≤ D) (hp : 0 ≤ m) :
    D^2*(D-m) ≤ D^3 - ∑ i ∈ s, d i ^ 3 := by
  have h : ∀ i ∈ s, d i^3 ≤ m^2 * d i := by
    intro i hi
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i hi) (hm i hi) 2) (h0 i hi)
  have hu := Finset.sum_le_sum h
  rw [← Finset.mul_sum, hs] at hu
  have hDm := mul_nonneg (mul_nonneg (hp.trans hD) hp) (sub_nonneg.mpr hD)
  nlinarith

/-- An absolute error per moment costs the weighted coefficient norm. -/
theorem polynomialCost (b u v r : ι → ℝ) (ε : ℝ)
    (h : ∀ i ∈ s, |u i - v i| ≤ ε * r i) :
    |(∑ i ∈ s, b i * u i) - ∑ i ∈ s, b i * v i| ≤
      ε * ∑ i ∈ s, |b i| * r i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_sub, abs_mul, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg (b i))

/-- A squared kernel times a quadratic cutoff controls mass even when
atoms outside the nominal interval are allowed. -/
theorem signedInterval (w x J : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hJ : ∀ i ∈ s, 0 ≤ J i)
    (hmax : ∀ i ∈ s, (x i)^2 ≤ 1 → J i ≤ 4) :
    (∑ i ∈ s, w i * J i) - (∑ i ∈ s, w i * (x i)^2 * J i) ≤
    4 * ∑ i ∈ s, if (x i)^2 ≤ 1 then w i else 0 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h0 := hw i hi
  have h1 := hJ i hi
  split
  next h =>
    have hu := mul_le_mul_of_nonneg_left (hmax i hi h) h0
    have hp := mul_nonneg (mul_nonneg h0 (sq_nonneg (x i))) h1
    linarith
  next h =>
    have hu := mul_le_mul_of_nonneg_left (le_of_not_ge h) (mul_nonneg h0 h1)
    nlinarith

/-- The nonnegative tail estimate applies to the true scaled measure. -/
theorem outsideEstimate (w T : ι → ℝ) (S : Finset ι) (hS : S ⊆ s)
    (c : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ S, c ≤ T i ^ 2) :
    c * (∑ i ∈ S, w i) ≤ ∑ i ∈ s, w i * T i ^ 2 := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ =>
    mul_nonneg (hw i hi) (sq_nonneg _)))
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (ht i hi) (hw i (hS hi))
end Finite

theorem spectralRank (k K a b : ℝ) (hk : 0<k) (hab : b<a)
    (h : k^2 * a ≤ k * (K*(1-b)+k*b)) :
    k ≤ K*(1-b)/(a-b) := by
  have hu : k*a ≤ K*(1-b)+k*b := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith
  rw [le_div_iff₀ (sub_pos.mpr hab)]
  linarith

theorem geometricRatio (t : ℝ) (hp : 0<t) (hu : t<1) :
    (1-t^3)/(t^2-t^3) = 1 + 1/t + 1/t^2 := by
  have hd : t^2-t^3 ≠ 0 := by
    rw [show t^2-t^3=t^2*(1-t) by ring]
    exact ne_of_gt (mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hu))
  field_simp
  ring

theorem quadraticWindow (w n t C : ℝ) (hw : w≤C*t) (ht : 0≤t)
    (hc : C≤n/2) :
    w ≤ n*t/2 := by
  nlinarith [mul_le_mul_of_nonneg_right hc ht]

theorem angularScale (a b : ℝ) :
    (a+b)^2-a^2=2*a*b+b^2 := by ring

theorem dyadicExponents :
    (5+6-15 : ℤ) = -4 ∧ (5+6-16 : ℤ) = -5 ∧
    (10*(2+1)-480/2 : ℤ) < -15 ∧ (5-5*2 : ℤ) = -5 ∧
    (4-20 : ℤ) < -8 := by norm_num

end MomentumWindows

#print axioms MomentumWindows.chordDiscrepancy
#print axioms MomentumWindows.polynomialCost
#print axioms MomentumWindows.signedInterval
#print axioms MomentumWindows.outsideEstimate
#print axioms MomentumWindows.spectralRank
#print axioms MomentumWindows.geometricRatio
#print axioms MomentumWindows.quadraticWindow
#print axioms MomentumWindows.angularScale
#print axioms MomentumWindows.dyadicExponents
