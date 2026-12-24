import CQC.CoverAnticommutation
import CQC.CoverEquality

/-! Final equality deduction from the saturation identities in Section 9.
In the qubit basis in which Z and X are the real Pauli matrices, ZX has
off-diagonal entries 1 and -1. Its term is the skew part of W. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy
open scoped Matrix ComplexOrder Kronecker

def reconstructed (Q R : Setting) (T C E : Mat B) : Mat AB :=
  (1/2 : ℝ) • ((1 : Mat A) ⊗ₖ T + axis Q.first ⊗ₖ (T * E)
    + axis R.first ⊗ₖ (T * C)
    + (axis Q.first * axis R.first) ⊗ₖ ((1/2 : ℝ) • (T * E * C - C * (T * E))))

theorem vanishing_skew {T C E : Mat B} (hc : Commute T C) (he : Commute T E)
    (hz : T * C = 0 ∨ T * E = 0) : T * E * C - C * (T * E) = 0 := by
  rcases hz with h|h
  · rw [he.eq, Matrix.mul_assoc, h, Matrix.mul_zero, ← he.eq,
      ← Matrix.mul_assoc C T, ← hc.eq, h, zero_mul, sub_zero]
  · rw [h, zero_mul, Matrix.mul_zero, sub_zero]

theorem records_from_identities {Q R : Setting} {M : Mat AB} {C E : Mat B}
    {c e : B → ℝ} (hp : unbiased Q.second R.second)
    (he : Resolves E Q.second e) (hc : Resolves C R.second c)
    (be : ∀ j, |e j| ≤ 1) (bc : ∀ j, |c j| ≤ 1)
    (te : Commute (redB M) E) (tc : Commute (redB M) C)
    (ha : redB M * (E * C + C * E) = 0)
    (hr : M = reconstructed Q R (redB M) C E) :
    HasRecord Q M ∨ HasRecord R M := by
  have z := qutrit_anticommutation hp he hc te tc ha
  have v := vanishing_skew tc te z.symm
  unfold reconstructed at hr
  rw [v,smul_zero] at hr
  rcases z with h|h
  · refine .inr ⟨C,c,hc,bc,tc,?_⟩
    simpa only [record,h,kronecker_zero,add_zero] using hr
  · refine .inl ⟨E,e,he,be,te,?_⟩
    simpa only [record,h,kronecker_zero,add_zero] using hr

end CQC.Cover.Physical
