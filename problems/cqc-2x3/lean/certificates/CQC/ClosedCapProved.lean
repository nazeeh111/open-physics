import CQC.CapProved
import CQC.CapClassification

/-! Actual all-rank conclusions on the closed cap. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
variable {Q R : Setting} {M : Mat AB}

theorem cap_quantitative (hp : paired Q R) (hs : State M)
    (hx : 0 < smallMean Q R M) (hz : 1999/2000 ≤ largeMean Q R M) :
    1/500*reserve Q R M ≤ Real.log 2*defect Q R M :=
  Cap.quantitative Weyl.cap_region hp hs hx hz

theorem cap_information (hp : paired Q R) (hs : State M)
    (hz : 1999/2000 ≤ largeMean Q R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  Cap.inequality Weyl.cap_region (by norm_num) hp hs hz

theorem cap_equality (hp : paired Q R) (hs : State M)
    (hz : 1999/2000 ≤ largeMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  Cap.classification Weyl.cap_region (by norm_num) hp hs hz

end CQC.Cover.Application

#print axioms CQC.Cover.Application.cap_quantitative
#print axioms CQC.Cover.Application.cap_information
#print axioms CQC.Cover.Application.cap_equality
