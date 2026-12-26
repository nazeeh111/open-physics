import CQC.TrialChosen
import CQC.TrialLabel
import CQC.TrialResult
import CQC.TestSharp

/-! The weighted estimate before the positive semidefinite
enlargement of the two square costs. The matrices J and L here are
the actual perturbations in the trial, i.e. divided by h in the
notation of the paper. The functions P, p and Y can be arbitrary. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem weighted_trial {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) {h : ℝ} (hh : 0 < h)
    {P p : ℝ → ℝ} (Y : ℝ → ℝ) {J L : Mat B} (hj : J.IsHermitian) (hl : L.IsHermitian)
    (hv : Supports (79/100) h (mean (bornTable Q M)) (mean (bornTable R M)) P p) :
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let K := chosen U V (mapped R M Y) (mapped Q M p) J L (79/100) h x z
    h*variance (bornTable R M) - 2*expect (redB M) (V*mapped R M Y) +
      expect (redB M) (mapped Q M P) -
      h*(79/100)*(expect (redB M) (evenCost J L) + z*expect (redB M) (oddCost U J L)) -
      gamma (redB M) (qroot (redB M)) K/h ≤ h*(2*Real.log 2 * defect Q R M) := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  let U := centeredScore Q M
  let x := mean (bornTable Q M)
  let z := mean (bornTable R M)
  have hy : (mapped R M Y).IsHermitian := likelihood_selfadjoint _ _
  have ht : (mapped Q M p).IsHermitian := likelihood_selfadjoint _ _
  have ht1 := label_trial R hi (chosen_star (centered_star Q M) (centered_star R M) hy ht
    hj hl (79/100) h x z) hh
  have hcost : expect (residual R M) (oddCost U J L) =
      expect (imbalance R.first M) (oddCost U J L) - z*expect (redB M) (oddCost U J L) := by
    rw [residual,sub_exp,scale_exp]
  rw [chosen_exp,residual_read R hs,residual_self R hs,hcost] at ht1
  have ht2 := normal_trial hp hi hj hl
  have ht3 := support_cost hp hi hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (information_estimate hp hs hi.1) hh.le)
  exact balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht1 ht2 ht3 hh (by norm_num)

end CQC.Cover.Physical.Bloch
