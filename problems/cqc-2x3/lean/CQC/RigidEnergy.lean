import CQC.RigidMoment
import CQC.SmallCost
import CQC.SmallScoreSize
import CQC.SmallGamma

/-! The two centered costs at the actual measurement frames. This
uses the second qubit observable with each of the two qutrit frames.
No compatibility of their individual conditional laws is assumed. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2400000

theorem rigid_label (Q : Setting) {M : Mat AB} (hi : Interior M) :
    0 ≤ labelCost Q M := by
  have hh : (readScore Q M).IsHermitian := likelihood_selfadjoint _ _
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3)
    (sk_nonneg (redB_psd hi.1.posSemidef) hh)).trans (label_skew Q hi.1)

theorem rigid_residual {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) : 0 ≤ rest Q R M := by
  have h0 : (0:Mat B).IsHermitian := by rw [IsHermitian,conjTranspose_zero]
  have h := odd_trial hp hi h0
  dsimp only at h
  simp only [symmProd, Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero,
    Testing.expect, trace_zero, Complex.zero_re, mul_zero, sub_zero] at h
  linarith only [h]

theorem rigid_cross (Q R : Setting) {M : Mat AB} (hi : Interior M) :
    variance (bornTable (cross Q R) M) ≤ variance (bornTable R M) + labelCost R M := by
  have h := rigid_label (cross Q R) hi
  rw [labelCost, measuredCost, mean_form, cross] at h
  rw [labelCost, measuredCost, mean_form, cross]
  dsimp only at h ⊢
  linarith only [h]

theorem rigid_second (Q : Setting) {M : Mat AB} (hs : State M) :
    ∑ j, weights Q.second M j * (scores Q.first Q.second M j - mean (bornTable Q M))^2 =
      variance (bornTable Q M) := by
  rw [variance_form, mean_form]
  have h (a b p : ℝ) : p*(a-b)^2 = p*a^2 - (2*b)*(p*a) + p*b^2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    weights_sum _ hs, pol_sum _ _ hs]
  ring

theorem rigid_moment (Q R : Setting) {M : Mat AB} (hs : State M) :
    momentCost Q R M =
      ∑ j, weights Q.second M j *
      ((scores Q.first Q.second M j ^ 2 - mean (bornTable Q M)^2) *
        scores R.first Q.second M j) := by
  rw [momentCost, ← mapped_id, mapped_product, imbalance_mapped _ _ hs,
    imbalance_mapped _ _ hs, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [center,id_eq]
  ring

theorem rigid_linear (Q R : Setting) {M : Mat AB} (hs : State M) :
    expect (imbalance R.first M) (centeredScore Q M) =
      ∑ j, weights Q.second M j *
        ((scores Q.first Q.second M j - mean (bornTable Q M))*scores R.first Q.second M j) := by
  rw [← mapped_id, imbalance_mapped _ _ hs]
  refine sum_congr rfl fun j _ => ?_
  simp only [center,id_eq]
  ring

theorem rigid_budget {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    49/50*labelCost R M + 17/20*rest Q R M ≤
      2*Real.log 2 * defect Q R M + reserve Q R M/2 := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have he : ∑ i, weights Q.second M i *
      (scores Q.first Q.second M i - mean (bornTable Q M)) = 0 := by
    rw [mean_form]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, pol_sum _ _ hs, weights_sum _ hs,
      one_mul, sub_self]
  have h := Rigidity.weighted hx hz (weights Q.second M) (scores Q.first Q.second M)
    (scores R.first Q.second M) (fun i => mass_nonneg (condA_psd _ hs.1 i))
    (abs_score _ _ hs.1) he
  have hov : ∑ i, weights Q.second M i *
      (scores R.first Q.second M i - mean (bornTable R M))^2 =
      variance (bornTable (cross Q R) M) := by
    have k := rigid_second (cross Q R) hs
    rw [mean_form] at k ⊢
    exact k
  rw [← rigid_linear Q R hs, ← rigid_moment Q R hs, rigid_second Q hs, hov] at h
  have ha := small_lifted hp hi hx hz (imaginary_gain hp hi)
  dsimp only at ha
  have hb := mul_le_mul_of_nonneg_right (Rigidity.square_le hx) (rigid_label R hi)
  have hc := mul_le_mul_of_nonneg_left (rigid_cross Q R hi) (sq_nonneg (mean (bornTable Q M)))
  unfold linearGain at ha
  unfold reserve
  linarith only [h,ha,hb,hc]

end CQC.Cover.Physical.Bloch
#print axioms CQC.Cover.Physical.Bloch.rigid_label
#print axioms CQC.Cover.Physical.Bloch.rigid_residual
#print axioms CQC.Cover.Physical.Bloch.rigid_cross
#print axioms CQC.Cover.Physical.Bloch.rigid_second
#print axioms CQC.Cover.Physical.Bloch.rigid_moment
#print axioms CQC.Cover.Physical.Bloch.rigid_linear
#print axioms CQC.Cover.Physical.Bloch.rigid_budget
