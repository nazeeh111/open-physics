import CQC.SmallGain
import CQC.SmallMoment
import CQC.SmallPhase

/-! The two entropy contributions before the odd trial. The cost
of the discarded coordinate is paid for by 17/20 of its signed
quadratic Jensen difference, without assuming that it is positive. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Cover.Boundary CQC.Entropy
open scoped Matrix ComplexOrder

theorem price_small {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    17/20 * hiddenCost Q.first R.first Q.second M ≤
      2 * hiddenGain Q.first R.first Q.second M := by
  rw [mean_form] at hx hz
  exact Small.local_gain (strict_ensemble hp Q.second hi) hx hz

theorem small_start {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    labelCost R M + phaseRemainder Q R M + correctedGap 1 Q.first R.first Q.second M -
      3/20*hiddenCost Q.first R.first Q.second M ≤ 2*Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hl : phaseCost (cross Q R) M - retained Q.first R.first Q.second M ≤
      2*Real.log 2 * crossedLoss (cross Q R) M :=
    phase_loss (Q := cross Q R) (X := Q.first) hp hi.1
  have ha : labelCost R M ≤ 2*Real.log 2 *
      (Fair.labelInfo R.first M - mutualBits (bornTable R M)) := measured_label_loss R hi.1
  rw [mul_assoc 2 (Real.log 2),decomposition hp hs]
  linarith only [ha,hl,correct_cost 1 Q R M,price_small hp hi hx hz]

theorem small_lifted {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5)
    (hr : hiddenCost Q.first R.first Q.second M ≤ rest Q R M) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    labelCost R M + 17/20*rest Q R M + linearGain Q R M +
      2*MomentLift.gamma x z*z*momentCost Q R M ≤ 2*Real.log 2 * defect Q R M := by
  have a := (lift_bound hp hi hx hz).2.2
  dsimp only
  unfold rest at hr ⊢
  linarith only [small_start hp hi hx hz,hr,a]

end CQC.Cover.Physical.Bloch
