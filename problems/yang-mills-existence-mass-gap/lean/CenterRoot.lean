import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite implications in "Electric center splittings for compact semisimple groups".
The group, transfer and limit arguments in the paper are separate. -/

namespace CenterRoot

section Detection
variable {I G : Type*} [CommMonoid G]

/-- A detected tuple or oriented product has a detected entry. -/
theorem detected (s : Finset I) (f : I → G)
    (h : (∏ i ∈ s, f i) ≠ 1) : ∃ i ∈ s, f i ≠ 1 := by
  by_contra bad
  apply h
  apply Finset.prod_eq_one
  intro i hi
  exact Classical.byContradiction (fun hn => bad ⟨i, hi, hn⟩)

/-- The whole cost dominates the least cost among detected factors. -/
theorem cost_of_detection (s : Finset I) (f : I → G)
    (c : I → ℝ) (q : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hq : ∀ i ∈ s, f i ≠ 1 → q ≤ c i)
    (h : (∏ i ∈ s, f i) ≠ 1) : q ≤ ∑ i ∈ s, c i := by
  obtain ⟨i, hi, hn⟩ := detected s f h
  exact le_trans (hq i hi hn) (Finset.single_le_sum hc hi)

/-- A character detects a tuple supported in one detected factor. -/
theorem one_factor [DecidableEq I] (s : Finset I) (j : I) (hj : j ∈ s)
    (x : G) (hx : x ≠ 1) : (∏ i ∈ s, if i = j then x else 1) ≠ 1 := by
  simpa [hj] using hx

end Detection

/-- Convex interpolation of two root coordinates. -/
theorem convex_absolute (x y t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    |(1-t)*x + t*y| ≤ (1-t)*|x| + t*|y| := by
  have h := abs_add_le ((1-t)*x) (t*y)
  rwa [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo] at h

/-- Strict decrease of squared norm along a nondegenerate Weyl chord. -/
theorem shorter (a b t d : ℝ) (hd : 0 < d) (ht : 0 < t) (hu : t < 1)
    (h : b = (1-t)*a + t*a - t*(1-t)*d) : b < a := by
  have hpos := mul_pos (mul_pos ht (sub_pos.mpr hu)) hd
  nlinarith

theorem minuscule (x : ℝ) (h : x = -1 ∨ x = 0 ∨ x = 1) : |x| = x^2 := by
  rcases h with rfl | rfl | rfl <;> simp

theorem minuscule_sum {I : Type*} (s : Finset I) (a : I → ℝ)
    (h : ∀ i ∈ s, a i = -1 ∨ a i = 0 ∨ a i = 1) :
    (∑ i ∈ s, |a i|) = ∑ i ∈ s, (a i)^2 := by
  exact Finset.sum_congr rfl fun i hi => minuscule _ (h i hi)

theorem spin_ratio (l : ℝ) : 4*(l*(l-1)/2) = l*(2*(l-1)) := by ring

theorem spin_separates (l : ℝ) (h : 4 < l) : 2*(l-1) < l*(l-1)/2 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < l-1 by linarith)]

/-- The improved matrix rank comparison from the kernel Cauchy estimate. -/
theorem rank_deficit (k D γ : ℝ) (hk : 0 < k)
    (h : (k-D)^2 ≤ k*(k-(k-1)*γ)) :
    (k-1)*γ ≤ 2*D-D^2/k := by
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hk]
  nlinarith

/-- The angular cost is t, the phase transition cost h. -/
theorem squared_transfer (s h t M : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (hm : 0 ≤ M)
    (a : 1-M ≤ (1+t)*(s+h)^2) :
    1-M-t-2*h ≤ s^2 := by
  by_cases hb : 1 ≤ s+h
  · nlinarith [sq_nonneg (s-1)]
  have hx : (s+h)^2 ≤ 1 := by
    nlinarith [mul_nonneg (add_nonneg hs hh) (show 0 ≤ 1-(s+h) by linarith)]
  have ht' := mul_le_mul_of_nonneg_left hx ht
  have he := mul_nonneg hh (show 0 ≤ 2-2*s-h by linarith)
  nlinarith

/-- Optimize with z = r^(1/8), y = sqrt(2r), t = b² and
s = sqrt(second deficit / invariant gap). -/
theorem logarithmic_transfer (s z y t : ℝ) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hu : z ≤ 1) (hy : y^2 = 2*z^8) (ht : 0 ≤ t)
    (a : 1-(4*z+5*y)^2 ≤ (1+t)*(s+z^2)^2) :
    1-134*z^2-t ≤ s^2 := by
  have hz2 : z^2 ≤ 1 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hu)]
  have hz4 : z^4 ≤ z^2 := by
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz2)]
  have hz8 : z^8 ≤ z^4 := by
    have h4 : 0 ≤ z^4 := by nlinarith [sq_nonneg (z^2)]
    nlinarith [mul_nonneg h4 (sub_nonneg.mpr (hz4.trans hz2))]
  have hb := squared_transfer s (z^2) t ((4*z+5*y)^2)
    hs (sq_nonneg _) ht (sq_nonneg _) a
  nlinarith [sq_nonneg (4*z-5*y)]

/-- The two-chain example keeps a positive loss after vacuum admixture. -/
theorem sharp_loss (ρ ε c γ δ : ℝ) (hρ : 0 < ρ) (hε : ε < 1) (hc : c < 1)
    (hg : ρ*γ = ρ-(1-ε)*(3+2*c)) (hd : ρ*δ = ρ-5*(1-ε)) :
    ρ*(γ-δ) = 2*(1-ε)*(1-c) ∧ δ < γ := by
  have h : ρ*(γ-δ) = 2*(1-ε)*(1-c) := by nlinarith
  refine ⟨h, ?_⟩
  apply lt_of_mul_lt_mul_left _ hρ.le
  nlinarith [mul_pos (sub_pos.mpr hε) (sub_pos.mpr hc)]

/-- The two incidences at each intermediate layer absorb errors uniformly. -/
theorem step_error (e c j : ℝ) (hj : 0 ≤ j) (he : e ≤ 2*c) :
    (j+1)*e-2*j*c ≤ e := by
  nlinarith [mul_le_mul_of_nonneg_left he hj]

/-- Sign normalization incurs no relative-mass factor. -/
theorem sign_pair (a b q δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (h1 : q ≤ δ*a^2) (h2 : q ≤ δ*b^2) : q ≤ δ*a*b := by
  rcases le_total a b with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hδ ha)]
  · nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hδ hb)]

end CenterRoot

#print axioms CenterRoot.detected
#print axioms CenterRoot.cost_of_detection
#print axioms CenterRoot.one_factor
#print axioms CenterRoot.convex_absolute
#print axioms CenterRoot.shorter
#print axioms CenterRoot.minuscule
#print axioms CenterRoot.minuscule_sum
#print axioms CenterRoot.spin_ratio
#print axioms CenterRoot.spin_separates
#print axioms CenterRoot.rank_deficit
#print axioms CenterRoot.squared_transfer
#print axioms CenterRoot.logarithmic_transfer
#print axioms CenterRoot.sharp_loss
#print axioms CenterRoot.step_error
#print axioms CenterRoot.sign_pair
