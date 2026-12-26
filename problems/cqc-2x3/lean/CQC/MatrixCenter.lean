import CQC.MatrixRoot
import CQC.FixedPhysical

/-! Centering the qutrit scores and the inexpensive one-coordinate
bound for the physical deficit. We preserve zero columns of the
original measured table in the centering identities. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def centeredScore (Q : Setting) (M : Mat AB) :=
  readScore Q M - mean (bornTable Q M) • (1 : Mat B)

theorem qroot_star {C : Mat B} (h : C.PosSemidef) : (qroot C).IsHermitian := by
  rw [qroot,dif_pos h.isHermitian]
  exact likelihood_selfadjoint _ _

theorem centered_star (Q : Setting) (M : Mat AB) : (centeredScore Q M).IsHermitian := by
  have h : (readScore Q M).IsHermitian := likelihood_selfadjoint _ _
  rw [centeredScore,IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,
    conjTranspose_one,h.eq]

theorem centered_skew (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    skew (redB M) (qroot (redB M)) (centeredScore Q M) =
      skew (redB M) (qroot (redB M)) (readScore Q M) := by
  have h := redB_psd hm
  have a : (readScore Q M).IsHermitian := likelihood_selfadjoint _ _
  have e := shift_skew a (qroot_star h) (mean (bornTable Q M))
  rwa [qroot_square h] at e

theorem score_column (Q : Setting) (M : Mat AB) (j : B) :
    outcomeScore Q M j = scores Q.first Q.second M j := by
  rw [outcomeScore,scores,u,pol,condA_table]
  have e : observed Q.second (redB M) j = mass (condA Q.second M j) :=
    congrFun (weights_readout Q.second M).symm j
  have a : observed Q.second (imbalance Q.first M) j =
      observed Q.second (condB Q.first M 0) j - observed Q.second (condB Q.first M 1) j := by
    simp only [imbalance,observed,coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,
      Complex.sub_re]
  rw [e,a,condB_table Q M,condB_table Q M]

theorem score_mean (Q : Setting) {M : Mat AB} (hs : State M) :
    expect (redB M) (readScore Q M) = mean (bornTable Q M) := by
  rw [readScore,likelihood_expectation,mean_form,← weights_readout]
  simp_rw [score_column]
  exact pol_sum _ _ hs

theorem score_centered (Q : Setting) {M : Mat AB} (hs : State M) :
    expect (redB M) (centeredScore Q M) = 0 := by
  have h := score_mean Q hs
  unfold Testing.expect at h ⊢
  rw [centeredScore,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,
    redB_trace,hs.2,Complex.sub_re,Complex.real_smul,_root_.mul_one,Complex.ofReal_re,h,sub_self]

theorem score_variance (Q : Setting) {M : Mat AB} (hs : State M) :
    expect (redB M) (centeredScore Q M * centeredScore Q M) = variance (bornTable Q M) := by
  have h := score_mean Q hs
  have k := score_second Q M
  rw [measuredCost] at k
  unfold Testing.expect at h k ⊢
  unfold centeredScore
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.one_mul,trace_sub,trace_smul,redB_trace,hs.2,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,Complex.one_re]
  linarith only [k,congrArg (fun a => mean (bornTable Q M)*a) h]

theorem cheap {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    2/3*skew (redB M) (qroot (redB M)) (centeredScore R M) -
      107/500*variance (bornTable Q M) ≤ 2*Real.log 2 * defect Q R M := by
  rw [centered_skew R hi.1.posSemidef]
  exact (sub_le_sub (label_skew R hi.1) le_rfl).trans (cheap_gap hp hi)

end CQC.Cover.Physical.Bloch
