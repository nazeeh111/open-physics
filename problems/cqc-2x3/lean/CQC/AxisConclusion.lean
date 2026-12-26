import CQC.AxisJoint
import CQC.AxisCross
import CQC.AxisLabel

/-! The sign and both directions of the record classification on the
two axes. Neither conclusion uses the computer-assisted regional bounds. -/
noncomputable section
namespace CQC.Cover.Physical
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder Kronecker

namespace Fair

theorem positive_or_record {Q R : Setting} {M : Mat AB} (hp : paired Q R)
    (hs : State M) (hf : Boundary.mean (bornTable Q M) = 0) (heq : defect Q R M = 0) :
    M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  have hq := fair_readout hs hf
  obtain ⟨hl,hd⟩ := (equality_split hs hp.1 hq).2 heq
  rcases hd with hz|prod
  · right
    have h : vonNeumann (redB M) + bits (firstMarg (bornTable R M)) -
        ∑ i, vonNeumann (condB R.first M i) = mutualBits (bornTable R M) := by
      rw [row_law]
      exact hl
    obtain ⟨E,e,ree,be,te,hn,hsum⟩ := label_saturation hs R h.le
    apply joint_saturation hp hs (fun i => (first_table Q M i).trans (hq i)) ree be te hn
    rw [hsum]
    rw [defect,quantum,diagonal_entropy hs hz] at heq
    linarith only [h,heq]
  exact .inl prod

theorem sign {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first)
    (hs : State M) (hf : Boundary.mean (bornTable Q M) = 0) :
    0 ≤ defect Q R M := (equality_split hs hp (fair_readout hs hf)).1

theorem either_zero {Q R : Setting} {M : Mat AB} (h : smallMean Q R M = 0) :
    Boundary.mean (bornTable Q M) = 0 ∨ Boundary.mean (bornTable R M) = 0 := by
  by_contra! nh
  exact (lt_min (abs_pos.mpr nh.1) (abs_pos.mpr nh.2)).ne h.symm

end Fair

/-- The two qubit frames are unbiased and one readout is fair.
No relation between the two qutrit frames is needed for this result. -/
theorem fair_information {Q R : Setting} {M : Mat AB} (h : unbiased Q.first R.first)
    (hs : State M) (hf : smallMean Q R M = 0) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  rcases Fair.either_zero hf with x|z
  · exact sub_nonneg.mp (Fair.sign h hs x)
  rw [add_comm]
  exact sub_nonneg.mp (Fair.sign (unbiased_reverse h) hs z)

/-- The qutrit unbiasedness hypothesis is used in the necessity
direction of equality. Products include both pure-marginal cases. -/
theorem fair_classification {Q R : Setting} {M : Mat AB} (hp : paired Q R)
    (hs : State M) (hf : smallMean Q R M = 0) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  refine ⟨fun heq => ?_,sufficient_equality hs hp⟩
  rcases Fair.either_zero hf with x|z
  · exact Fair.positive_or_record hp hs x heq
  have hr : paired R Q := ⟨unbiased_reverse hp.1,unbiased_reverse hp.2⟩
  have he : defect R Q M = 0 := by rw [defect,add_comm]; exact heq
  exact (Fair.positive_or_record hr hs z he).imp id Or.symm

/-- For the remaining cases only the strictly biased sign with strictness
off products is needed. The published four-region implication gives one
way to supply it. -/
theorem classification_from_regions (inputs : Application.Inputs)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  rcases (mean_order Q R M).1.eq_or_lt with h|h
  · exact fair_classification hp hs h.symm
  exact full_biased_equality inputs hs hp h

end CQC.Cover.Physical
