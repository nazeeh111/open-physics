import CQC.VerifiedU01
import CQC.DiskPairU01_0011
import CQC.MatrixU01At0011

/-! The eleventh unrestricted rectangle meets the first one at z = 3/8.
The same argument applies to states on either side of the common edge,
including singular states and the edge at zero smaller mean. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Eleven
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem verified : rU01_0011.Verified := by
  refine Entry.verified_two ?_ ?_ ?_ ?_ Enclose.ReplayU01_0011.through Sweep.diskU01_0011
  · decide +kernel
  · exact Sweep.rowsU01_0011
  · decide +kernel
  · decide +kernel

variable {Q R : Setting} {M : Mat AB}

def Region (x z : ℝ) :=
  (x ≤ 1/100 ∧ z ∈ Set.Icc (59/160) (2/5)) ∨
  (x ≤ 1/25 ∧ z ∈ Set.Icc (3/8) (2/5))

theorem coordinates (hx : smallMean Q R M ≤ 1/25)
    (hz : largeMean Q R M ∈ Set.Icc (3/8) (2/5)) :
    rU01_0011.Covers Q R M := by
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 37500000) (Geometry.coord 40000000)
  rw [show Geometry.coord 0 = 0 by norm_num [Geometry.coord],
      show Geometry.coord 4000000 = 1/25 by norm_num [Geometry.coord],
      show Geometry.coord 37500000 = 3/8 by norm_num [Geometry.coord],
      show Geometry.coord 40000000 = 2/5 by norm_num [Geometry.coord]]
  exact ⟨⟨(mean_order Q R M).1,hx⟩,hz⟩

theorem covered (h : Region (smallMean Q R M) (largeMean Q R M)) :
    ∃ r : Entry, r.Verified ∧ r.Covers Q R M := by
  rcases h with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · rcases le_total (largeMean Q R M) (3/8) with left|right
    · exact ⟨rU01_0001,U01.verified,U01.coordinates hx ⟨hz.1,left⟩⟩
    · exact ⟨rU01_0011,verified,coordinates (hx.trans (by norm_num)) ⟨right,hz.2⟩⟩
  exact ⟨rU01_0011,verified,coordinates hx hz⟩

theorem regional (atoms : AtomTests) (hp : paired Q R) (hs : State M)
    (h : Region (smallMean Q R M) (largeMean Q R M)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  obtain ⟨_,hv,hc⟩ := covered h
  exact Entry.classified atoms hv hp hs hc

theorem quantitative (atoms : AtomTests) (hp : paired Q R) (hs : State M)
    (h : Region (smallMean Q R M) (largeMean Q R M)) (hx : 0 < smallMean Q R M) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  obtain ⟨_,hv,hc⟩ := covered h
  exact Entry.quantitative atoms hv hp hs hc hx

end CQC.Cover.Boxes.Recorded.Eleven
#print axioms CQC.Cover.Boxes.Recorded.Eleven.verified
#print axioms CQC.Cover.Boxes.Recorded.Eleven.coordinates
#print axioms CQC.Cover.Boxes.Recorded.Eleven.covered
#print axioms CQC.Cover.Boxes.Recorded.Eleven.regional
#print axioms CQC.Cover.Boxes.Recorded.Eleven.quantitative
