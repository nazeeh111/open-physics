import CQC.SmallGamma
import CQC.TrialSignal

/-! Completing the square against the centered second readout
retains the skew term and the full polarized price. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem label_square (R : Setting) {M : Mat AB} (hi : Interior M)
    {K : Mat B} (hk : K.IsHermitian) :
    let C := redB M
    let V := centeredScore R M
    let z := mean (bornTable R M)
    2/3*skew C (qroot C) V + 2*bil C V K + 2*z*expect C K - pricing C K ≤
    labelCost R M + 2*expect (imbalance R.first M) K := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have h := centered_label R hi ((centered_star R M).sub hk)
  have hp := price_diff (redB M) (centeredScore R M) K
  change gamma (redB M) (qroot (redB M)) (centeredScore R M-K) = _ at hp
  rw [exp_sub,residual_read R hs,hp,residual,sub_exp,scale_exp] at h
  have ht : pricing (redB M) (centeredScore R M) = variance (bornTable R M) -
      2/3*skew (redB M) (qroot (redB M)) (centeredScore R M) := by
    rw [pricing,gamma,score_variance R hs]
  rw [ht] at h
  dsimp only
  linarith only [h]

end CQC.Cover.Physical.Bloch
