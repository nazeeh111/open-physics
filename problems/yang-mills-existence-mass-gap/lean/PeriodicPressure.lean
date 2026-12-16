import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite comparisons in "Shorter periods at fixed bare coupling for a Wilson
trajectory". The first theorem that sums over indices proves the one-ratio
diagonal bound for finite reference measures, absorbing weights into the
displayed masses. Conditional density estimates and continuum integrals
remain mathematical hypotheses.
-/

namespace PeriodicPressure

private theorem pair {x y p q c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (h : x * y ≤ c ^ 2 * p * q) :
    2 * (x * y) ≤ c * (x * p + y * q) := by
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)
  have hs : (2 * (x * y)) ^ 2 ≤ (c * (x * p + y * q)) ^ 2 := by
    nlinarith only [hh, sq_nonneg (c * (x * p - y * q))]
  have hr : 0 ≤ c * (x * p + y * q) := by positivity
  nlinarith only [hs, hr]

/-- A crossed pointwise comparison bounds the total diagonal mass. -/
theorem finite_diagonal {α : Type*} [Fintype α] (R : α → ℝ) (P : α → α → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hR : ∀ a, 0 ≤ R a) (hP : ∀ a b, 0 ≤ P a b)
    (ht : ∀ a, ∑ b, P a b = 1)
    (h : ∀ a b, R a * R b ≤ c ^ 2 * P a b * P b a) :
    ∑ a, R a ≤ c := by
  have hp (a b : α) := pair (hR a) (hR b) (hP a b) (hP b a) hc (h a b)
  have hsum : ∑ a, ∑ b, 2 * (R a * R b) ≤
      ∑ a, ∑ b, c * (R a * P a b + R b * P b a) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp a b
  have hs : ∑ a, ∑ b, R a * P a b = ∑ a, R a := by
    simp_rw [← Finset.mul_sum, ht, mul_one]
  have hr : ∑ a, ∑ b, R b * P b a = ∑ a, R a := by
    rw [Finset.sum_comm]
    exact hs
  simp_rw [← Finset.mul_sum] at hsum
  rw [← Finset.sum_mul] at hsum
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [hs, hr] at hsum
  by_contra! hbad
  nlinarith only [hsum, hc, hbad]


/-- Weight on the long period after normalizing a secant by volume. -/
theorem secant {s v P : ℝ} (hv : 0 < v) (hs : 2 * v ≤ s) (hP : s < P) :
    1 / 2 ≤ (1 - v / s) / (1 - v / P) := by
  have hs' : 0 < s := by linarith
  have hP' := hs'.trans hP
  have ha : v / s ≤ 1 / 2 := (div_le_iff₀ hs').mpr (by linarith)
  have hb : 0 < 1 - v / P := sub_pos.mpr ((div_lt_one hP').mpr (by linarith))
  apply (le_div_iff₀ hb).mpr
  linarith only [ha, div_pos hv hP']

/-- The retained fully marked pressure can absorb the short-volume error. -/
theorem reflected {w H long short d : ℝ} (hw : 1 / 16 ≤ w) (hH : 0 ≤ H)
    (hd : 0 ≤ d) (he : d ≤ H / 32) (hl : long ≤ -H)
    (h : short ≤ w * long + (1 - w) * d) : short ≤ -H / 32 := by
  have hp : 0 ≤ w := by linarith
  nlinarith only [he, h, mul_nonneg hp hd, mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_right hw hH]

/-- Thermal trace absorption from pressure at half the time or earlier. -/
theorem thermal {F T a C : ℝ} (hF : 0 ≤ F) (hT : T ≤ F)
    (ha : 0 ≤ a) (hb : a ≤ 1 / 2) (h : F ≤ C + a * T) :
    F ≤ 2 * C := by
  linarith only [h, mul_le_mul_of_nonneg_left hT ha,
    mul_le_mul_of_nonneg_right hb hF]

end PeriodicPressure

#print axioms PeriodicPressure.finite_diagonal
#print axioms PeriodicPressure.reflected
#print axioms PeriodicPressure.secant
#print axioms PeriodicPressure.thermal
