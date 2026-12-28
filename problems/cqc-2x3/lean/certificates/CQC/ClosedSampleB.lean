import CQC.RectProved
import CQC.ClosedAxis
import CQC.BoundedRegion

/-! The information bound and equality criterion on the closed
bounded rectangle. No assertion about another record is assumed. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.SampleB01_0073
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

theorem information {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (26218159/100000000) (26615565/100000000))
    (hz : largeMean Q R M ∈ Set.Icc (27666666/100000000) (28333333/100000000)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  have h := coordinates hx hz
  exact ⟨Entry.quantitative_closed verified_atoms verified hp hs h,
    Entry.classified verified_atoms verified hp hs h⟩

#print axioms information

end CQC.Cover.Boxes.Recorded.SampleB01_0073
