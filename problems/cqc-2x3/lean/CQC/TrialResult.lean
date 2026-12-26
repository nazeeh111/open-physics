import CQC.TrialPrice
import CQC.TrialQuadratic
import CQC.TrialSupport
import CQC.TrialSignal

/-! Integration of the normal trial for a genuine state. Neither
the signal nor the density matrix is required to be real. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

theorem average_price (C D N W P J L : Mat B) (x y : ℝ) {z : ℝ} (hz : z^2 < 1) :
    Avg (fun r => discounted C D N W (swing P J L r) x y z r)
      (2*expect (star W) P + (x^2+y^2)*MomentLift.H z -
        (expect C (P*P) + expect C (evenCost J L) + expect D (oddCost P J L)) -
        2*x*(expect C P + expect N (offset P J L z))) :=
  ((((swing_avg (star W) P J L).smul 2).add (recip_total hz (x^2+y^2))).sub
    ((even_avg C P J L).add (odd_avg D P J L))).sub
    (((swing_avg C P J L).add (swing_extra N P J L hz)).smul (2*x))

end CQC.Testing.Trial

namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem normal_trial {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) {J L : Mat B} (hj : J.IsHermitian) (hl : L.IsHermitian) :
    let P := centeredScore Q M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M);
    -expect (redB M) (evenCost J L) - expect (imbalance R.first M) (oddCost P J L) -
      2*x*expect (residual R M) (offset P J L z) ≤ phaseRemainder Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hz : mean (bornTable R M)^2 < 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (mean_open hp hi)
  have ha := average_price (redB M) (imbalance R.first M) (residual R M) (signal Q R M)
    (centeredScore Q M) J L (mean (bornTable Q M)) (trace (signal Q R M)).im hz
  have hb := phase_trial hp hi.1 ha.1 (fun t ht =>
    ⟨_, (price_normal hp hs (swing_star (centered_star Q M) hj hl (parameter t)) t
      (den_pos hz (parameter_mem ht))).symm.le⟩)
  rw [ha.2,signal_read hp hs,(signal_components hp hs.1).2,
    score_variance Q hs,score_centered Q hs] at hb
  dsimp only
  rw [phaseRemainder,← mean_form Q M,← mean_form R M,slope_abs]
  linarith only [hb]

end CQC.Cover.Physical.Bloch
