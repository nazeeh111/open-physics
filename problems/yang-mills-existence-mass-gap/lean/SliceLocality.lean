import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite-mixture part of the plateau obstruction in slice-locality.tex.
The infinite-volume and functional-calculus arguments are analytic.
-/
namespace SliceLocality

open scoped BigOperators

theorem secondMoment {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * x i)^2 ≤ (∑ i, p i) * (∑ i, p i * (x i)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => hp i
  · exact fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  · intro i _
    ring

theorem fourthMoment {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * x i)^4 ≤ (∑ i, p i)^3 * (∑ i, p i * (x i)^4) := by
  have h₁ := secondMoment p x hp
  have h₂ := secondMoment p (fun i => (x i)^2) hp
  simp only [← pow_mul] at h₂
  calc
    _ = ((∑ i, p i * x i)^2)^2 := by ring
    _ ≤ ((∑ i, p i) * (∑ i, p i * (x i)^2))^2 := by
      exact pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (∑ i, p i)^2 * (∑ i, p i * (x i)^2)^2 := by ring
    _ ≤ (∑ i, p i)^2 * ((∑ i, p i) * (∑ i, p i * (x i)^4)) := by
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

/-- Quantitative three-level obstruction without assuming mass one. -/
theorem plateau (a b c e : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (he' : e ≤ 1)
    (hm : b^4 ≤ a^3 * c) (h₀ : a ≤ 1 + e)
    (h₁ : 1 - e ≤ b) (h₄ : c ≤ e) :
    (1 - e)^4 ≤ (1 + e)^3 * e := by
  calc
    _ ≤ b^4 := pow_le_pow_left₀ (sub_nonneg.mpr he') h₁ 4
    _ ≤ a^3 * c := hm
    _ ≤ a^3 * e := mul_le_mul_of_nonneg_left h₄ (pow_nonneg ha _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h₀ 3) he

theorem threshold (e : ℝ) (he : 0 ≤ e)
    (h : (1 - e)^4 ≤ (1 + e)^3 * e) : 1/5 < e := by
  by_contra! hu
  have left : ((4 : ℝ)/5)^4 ≤ (1-e)^4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have right : (1+e)^3*e ≤ ((6 : ℝ)/5)^3*(1/5) :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 3)
      hu he (by norm_num)
  linarith only [left, right, h]

#print axioms secondMoment
#print axioms fourthMoment
#print axioms plateau
#print axioms threshold

end SliceLocality
