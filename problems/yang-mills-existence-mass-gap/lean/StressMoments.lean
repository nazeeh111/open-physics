import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite Hankel-matrix implication in section 6 of
"Energy weights and local improvements of the stress tensor".
The normalized polynomial lower bound and positivity are hypotheses
obtained from the spectral measure in the paper. No reconstruction or
Stieltjes existence theorem is assumed as a new axiom.
-/

noncomputable section
namespace StressMoments
open Finset

def hankel (n : ℕ) (m c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), m (i+j) * c i * c j

def remainder (m : ℕ → ℝ) (L : ℝ) (j : ℕ) : ℝ :=
  m j - (if j=0 then L else 0)

theorem scale (n : ℕ) (m c : ℕ → ℝ) (z : ℝ) :
    hankel n m (fun i => z*c i) = z^2 * hankel n m c := by
  unfold hankel
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem atom (n : ℕ) (m c : ℕ → ℝ) (L : ℝ) :
    hankel n (remainder m L) c = hankel n m c - L*(c 0)^2 := by
  unfold hankel remainder
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [sum_eq_single 0]
  · rw [sum_eq_single 0]
    · simp [pow_two, mul_assoc]
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    simp [hi]
  · simp

theorem shifted (n : ℕ) (m c : ℕ → ℝ) (L : ℝ) :
    hankel n (fun j => remainder m L (j+1)) c =
      hankel n (fun j => m (j+1)) c := by
  simp [hankel, remainder]

/-- The bound on normalized coefficients is equivalent to subtracting
an atom of weight L at zero from the unshifted Hankel matrix. -/
theorem floor_iff {m : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (positive : ∀ c, 0 ≤ hankel n m c) :
    (∀ c, c 0 = 1 → L ≤ hankel n m c) ↔
      (∀ c, 0 ≤ hankel n (remainder m L) c) := by
  constructor
  · intro h c
    rw [atom]
    by_cases h0 : c 0 = 0
    · simpa [h0] using positive c
    have hl := h (fun i => (c 0)⁻¹*c i) (inv_mul_cancel₀ h0)
    rw [scale] at hl
    have hr := mul_le_mul_of_nonneg_left hl (sq_nonneg (c 0))
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul] at hr
    linarith only [hr]
  · intro h c hc
    have h' := h c
    rw [atom, hc, one_pow, mul_one] at h'
    linarith only [h']

#print axioms scale
#print axioms atom
#print axioms shifted
#print axioms floor_iff

end StressMoments
