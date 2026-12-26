import CQC.TrialPhysical
import CQC.ScoreLaws

/-! Pairing the possibly non-Hermitian phase signal with the actual
centered readout yields the classical variance. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem signal_pair {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hm : M.PosSemidef) (p : ℝ → ℝ) :
    expect (star (signal Q R M)) (mapped Q M p) =
      expect (imbalance Q.first M) (mapped Q M p) := by
  have he : star (mapped Q M p) = mapped Q M p := likelihood_selfadjoint _ _
  rw [← real_star_swap,he,mapped,likelihood_expectation,likelihood_expectation]
  simp_rw [signal_mean hp hm,signal_sample _ _ hm]

theorem residual_read (Q : Setting) {M : Mat AB} (hs : State M) :
    expect (residual Q M) (centeredScore Q M) = variance (bornTable Q M) := by
  have h := residual_self Q hs id
  rwa [mapped_id,score_variance Q hs] at h

theorem signal_read {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) :
    expect (star (signal Q R M)) (centeredScore Q M) = variance (bornTable Q M) := by
  rw [← mapped_id, signal_pair hp hs.1,mapped_id]
  have a := residual_read Q hs
  have b := score_centered Q hs
  rw [residual] at a
  unfold Testing.expect at a b ⊢
  rwa [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul,b,mul_zero,sub_zero] at a

end CQC.Cover.Physical.Bloch
