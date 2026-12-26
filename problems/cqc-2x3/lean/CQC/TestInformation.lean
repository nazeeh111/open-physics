import CQC.TestDecomposition

/-! The information estimate for arbitrary coefficients for which the
discarded-coordinate comparison holds. The next module supplies the
published coefficient from the proved sharp estimate. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open CQC.Cover.Plane CQC.Cover.Boundary Finset
open scoped Matrix ComplexOrder

def corrected (c u v : ℝ) := 2*phi u v - c*u^2*(Hidden.f (v^2)-1)

def correctedGap (c : ℝ) (X Z : Frame A) (Y : Frame B) (M : Mat AB) :=
  (∑ j, weights Y M j * corrected c (scores X Y M j) (scores Z Y M j)) -
    corrected c (pol X (redA M)) (pol Z (redA M))

def phaseRemainder (Q R : Setting) (M : Mat AB) :=
  phaseCost (cross Q R) M -
    (pol Q.first (redA M)^2 + side Q.first R.first (redA M)^2) *
      Hidden.f (pol R.first (redA M)^2) - variance (bornTable Q M)

theorem corrected_sum (c : ℝ) (X Z : Frame A) (Y : Frame B) (M : Mat AB) :
    (∑ j, weights Y M j * corrected c (scores X Y M j) (scores Z Y M j)) =
      2*(∑ j, weights Y M j*phi (scores X Y M j) (scores Z Y M j)) -
      c*retained X Z Y M +
      c*(∑ j, weights Y M j * (other X Z Y M j^2*Hidden.f (scores Z Y M j^2))) +
      c*(∑ j, weights Y M j * scores X Y M j^2) := by
  unfold retained
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold corrected
  ring

theorem correct_cost (c : ℝ) (Q R : Setting) (M : Mat AB) :
    labelCost R M + c*phaseRemainder Q R M +
      correctedGap c Q.first R.first Q.second M =
    labelCost R M + c*(phaseCost (cross Q R) M - retained Q.first R.first Q.second M) +
      c*hiddenCost Q.first R.first Q.second M + 2*planarGap Q.first R.first Q.second M := by
  rw [phaseRemainder,variance_form,correctedGap,corrected_sum,corrected,hiddenCost,planarGap]
  ring

theorem information_cost {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) (hm : M.PosDef) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hidden : c*hiddenCost Q.first R.first Q.second M ≤
      2*hiddenGain Q.first R.first Q.second M) :
    labelCost R M + c*phaseRemainder Q R M + correctedGap c Q.first R.first Q.second M ≤
    2*Real.log 2 * defect Q R M := by
  rw [correct_cost]
  exact two_losses hp hs hm hc hc' hidden

end CQC.Cover.Physical.Bloch
