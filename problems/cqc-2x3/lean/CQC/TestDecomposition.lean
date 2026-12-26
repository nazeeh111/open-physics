import CQC.TestRetained
import CQC.PlaneProjection

/-! The two data-processing losses and the planar entropy gap. We
work with natural logarithms only after multiplying the bit-valued
information deficit by log 2. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Finset CQC.Entropy CQC.Cover.Plane CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def cross (Q R : Setting) : Setting := ⟨R.first,Q.second⟩

def planarGap (X Z : Frame A) (Y : Frame B) (M : Mat AB) :=
  (∑ j, weights Y M j * phi (scores X Y M j) (scores Z Y M j)) -
    phi (pol X (redA M)) (pol Z (redA M))

def hiddenGain (X Z : Frame A) (Y : Frame B) (M : Mat AB) :=
  Hidden.holevo (weights Y M)
    (fun j => scores X Y M j ^ 2 + scores Z Y M j ^ 2 + other X Z Y M j ^ 2)
    (pol X (redA M)^2 + pol Z (redA M)^2 + side X Z (redA M)^2) -
  Hidden.holevo (weights Y M) (fun j => scores X Y M j ^ 2 + scores Z Y M j ^ 2)
    (pol X (redA M)^2 + pol Z (redA M)^2)

def hiddenCost (X Z : Frame A) (Y : Frame B) (M : Mat AB) :=
  (∑ j, weights Y M j * (other X Z Y M j ^ 2 * Hidden.f (scores Z Y M j ^ 2))) -
    side X Z (redA M)^2 * Hidden.f (pol Z (redA M)^2)

def labelCost (Q : Setting) (M : Mat AB) := fullCost Q.first M - measuredCost Q M

theorem gain_nonneg {X Z : Frame A} (h : unbiased X Z) (Y : Frame B) {M : Mat AB}
    (hs : State M) : 0 ≤ hiddenGain X Z Y M :=
  sub_nonneg.mpr (Hidden.forget_third (ensemble h Y hs))

theorem column_gap {X Z : Frame A} (h : unbiased X Z) (Y : Frame B) {M : Mat AB}
    (hs : State M) :
    Real.log 2 * (Fair.ensembleInfo Y M - Fair.info X Y M - Fair.info Z Y M) =
      planarGap X Z Y M + hiddenGain X Z Y M := by
  have a := table_info ⟨X,Y⟩ hs
  have b := table_info ⟨Z,Y⟩ hs
  dsimp only at a b
  rw [planarGap,split,hiddenGain,mul_sub,mul_sub,block_info h Y hs,a,b]
  ring

theorem decomposition {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) :
    Real.log 2 * defect Q R M =
    Real.log 2 * (Fair.labelInfo R.first M - mutualBits (bornTable R M)) +
    Real.log 2 * crossedLoss (cross Q R) M +
    (planarGap Q.first R.first Q.second M + hiddenGain Q.first R.first Q.second M) := by
  rw [← column_gap hp _ hs,crossedLoss,cross]
  change Real.log 2 * (quantum M - (Fair.info Q.first Q.second M + Fair.info R.first R.second M)) =
    Real.log 2 * (Fair.labelInfo R.first M - Fair.info R.first R.second M) +
    Real.log 2 * (quantum M - (Fair.labelInfo R.first M + Fair.ensembleInfo Q.second M -
      Fair.info R.first Q.second M)) +
    Real.log 2 * (Fair.ensembleInfo Q.second M - Fair.info Q.first Q.second M - Fair.info R.first Q.second M)
  ring

theorem first_estimate {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) (hm : M.PosDef) :
    labelCost R M + 2 * planarGap Q.first R.first Q.second M ≤
    2*Real.log 2 * defect Q R M := by
  rw [mul_assoc,decomposition hp hs,labelCost]
  have h := mul_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    (cross_nonnegative (cross Q R) hs)
  linarith only [measured_label_loss R hm,h,gain_nonneg hp Q.second hs]

theorem two_losses {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) (hm : M.PosDef) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hidden : c*hiddenCost Q.first R.first Q.second M ≤
      2*hiddenGain Q.first R.first Q.second M) :
    labelCost R M + c*(phaseCost (cross Q R) M - retained Q.first R.first Q.second M) +
      c*hiddenCost Q.first R.first Q.second M + 2*planarGap Q.first R.first Q.second M ≤
    2*Real.log 2 * defect Q R M := by
  have hl := phase_loss (Q := cross Q R) (X := Q.first) hp hm
  have hl' : phaseCost (cross Q R) M - retained Q.first R.first Q.second M ≤
      2*Real.log 2 * crossedLoss (cross Q R) M := hl
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (cross_nonnegative (cross Q R) hs)
  have he := (mul_le_mul_of_nonneg_left hl' hc).trans (mul_le_of_le_one_left hn hc')
  rw [mul_assoc 2 (Real.log 2),decomposition hp hs,labelCost]
  linarith only [he,hidden,measured_label_loss R hm]

end CQC.Cover.Physical.Bloch
