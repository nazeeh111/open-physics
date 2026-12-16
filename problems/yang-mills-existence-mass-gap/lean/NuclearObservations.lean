import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite interpolation and scalar spectral estimates for
"Nuclearity of the reflection map for local Wilson observations".
The existence of the extremal columns, the reflection hypotheses and the
infinite-dimensional limiting arguments are external to this file.
-/

namespace NuclearObservations
open Matrix

/-- Given the maximum-volume inequalities, all coefficients of a
slice in the selected basis have modulus at most one. -/
theorem coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : ι → ℂ) (hn : A.det ≠ 0)
    (hm : ∀ i, ‖(A.updateCol i b).det‖ ≤ ‖A.det‖) :
    ∃ c : ι → ℂ, A *ᵥ c = b ∧ ∀ i, ‖c i‖ ≤ 1 := by
  refine ⟨A.det⁻¹ • A.cramer b, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ hn, one_smul]
  · intro i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, norm_mul, norm_inv]
    have hh : 0 < ‖A.det‖ := norm_pos_iff.mpr hn
    exact (mul_le_mul_of_nonneg_left (hm i) (inv_nonneg.mpr hh.le)).trans_eq
      (inv_mul_cancel₀ hh.ne')

/-- The replacement by actual slices, for complex test values at
an arbitrary tuple of unit inputs. -/
theorem actual_slices {ι : Type*} [Fintype ι] {ε : ℝ} {f g : ℂ}
    (F G c : ι → ℂ) (hg : g = ∑ i, c i * G i)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hf : ‖f - g‖ ≤ ε)
    (hs : ∀ i, ‖F i - G i‖ ≤ ε) :
    ‖f - ∑ i, c i * F i‖ ≤ (1 + (Fintype.card ι : ℝ)) * ε := by
  have he : f - ∑ i, c i * F i =
      (f-g) - ∑ i, c i * (F i - G i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hg]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hle : ‖∑ i, c i * (F i - G i)‖ ≤ ∑ _i : ι, ε := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hs i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, one_mul]
    using add_le_add hf hle

/-- The recursive error bound after at least one lower cut. -/
theorem recursion {q r ε : ℝ} (k : ℕ) (hq : q ≤ r) (hr : 0 ≤ r)
    (he : 0 ≤ ε) :
    (1+q)*ε + q*(1+r)^(k+1)*ε ≤ (1+r)^(k+2)*ε := by
  have h₁ : 0 ≤ (1+r)^(k+1) := pow_nonneg (by linarith) _
  have h₂ : 1+r ≤ (1+r)^(k+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  rw [← add_mul, pow_succ (1+r) (k+1)]
  refine mul_le_mul_of_nonneg_right ?_ he
  nlinarith only [h₂, hq, mul_le_mul_of_nonneg_right hq h₁]

/-- The discarded part of a heat factor at one energy. -/
theorem omitted {d g E x : ℝ} (hd : 0 ≤ d) (hg : d ≤ g)
    (hx : 0 ≤ x) (hE : E ≤ x) :
    Real.exp (-(g*x)) ≤ Real.exp (-(d*E/2)) * Real.exp (-(d*x/2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hg hx, mul_le_mul_of_nonneg_left hE hd]

/-- The scalar multiplier in the two-cut time-zero estimate. -/
theorem shift {t h x : ℝ} (ht : 0 < t) (hh : 0 ≤ h) :
    (1 - Real.exp (-(h*x))) * Real.exp (-(t*x)) ≤ h / t := by
  have hu : 1 - Real.exp (-(h*x)) ≤ h*x := by
    linarith only [Real.add_one_le_exp (-(h*x))]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) ht).mpr
  rw [mul_assoc, mul_comm x]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp (t*x)]) hh

#print axioms coefficients
#print axioms actual_slices
#print axioms recursion
#print axioms omitted
#print axioms shift
end NuclearObservations
