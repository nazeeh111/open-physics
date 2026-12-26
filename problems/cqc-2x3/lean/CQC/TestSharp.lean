import CQC.TestInformation
import CQC.HiddenComplete

/-! The coefficient in the all-rank paper. This statement concerns
actual physical inputs and has no numerical or analytic hypothesis. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open scoped Matrix ComplexOrder

theorem priced_third {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hs : State M) :
    79/100*hiddenCost X Z Y M ≤ 2*hiddenGain X Z Y M := by
  have he : Hidden.cStar * hiddenCost X Z Y M ≤ 2*hiddenGain X Z Y M :=
    Hidden.weighted_coordinate (ensemble hp Y hs)
  rcases le_total 0 (hiddenCost X Z Y M) with h|h
  · have hc : 79/100 ≤ Hidden.cStar :=
      le_trans (by norm_num [Hidden.ca]) Hidden.root_spec.2.2.2.1
    exact (mul_le_mul_of_nonneg_right hc h).trans he
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans
    (mul_nonneg (by norm_num) (gain_nonneg hp Y hs))

/-- Twice the natural-logarithm information deficit dominates
the two measured costs and the corrected planar Jensen difference. -/
theorem information_estimate {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) (hm : M.PosDef) :
    labelCost R M + 79/100*phaseRemainder Q R M +
      correctedGap (79/100) Q.first R.first Q.second M ≤ 2*Real.log 2 * defect Q R M :=
  information_cost hp hs hm (by norm_num) (by norm_num) (priced_third hp _ hs)

end CQC.Cover.Physical.Bloch
