import CQC.SpecialRegions
import CQC.RectProved

/-! Discharge the fixed quantum comparisons. The scalar cover remains
a separate premise of every theorem in this file. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem all_from_scalar_cover (tiles : TileConditions) (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_rectangle_inputs verified_atoms tiles hp hs

theorem relative_from_scalar_cover (tiles : TileConditions) (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1+Relative.rate Q R M))*quantum M ≤ defect Q R M :=
  relative_from_rectangle_inputs verified_atoms tiles hp hs

theorem cqc_bits_from_scalar_cover (tiles : TileConditions) (hp : paired Q R) (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  (all_from_scalar_cover tiles hp hs).2.1

end CQC.Cover.Application

#print axioms CQC.Cover.Application.all_from_scalar_cover
#print axioms CQC.Cover.Application.relative_from_scalar_cover
#print axioms CQC.Cover.Application.cqc_bits_from_scalar_cover
