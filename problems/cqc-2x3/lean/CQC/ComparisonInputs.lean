import CQC.MatrixInputs
import CQC.WeylCap

/-! A single interface for the four remaining families of estimates.
None takes a bipartite density matrix as an input. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Geometry CQC.Entropy
open scoped Matrix ComplexOrder

theorem all_from_comparisons
    (small : SmallChecks) (low : Weyl.Test 0) (high : Weyl.Test (1/20)) (boxes : Boxes.Checks)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_matrices small ⟨high.endpoint,low.endpoint⟩ boxes hp hs

theorem relative_from_comparisons
    (small : SmallChecks) (low : Weyl.Test 0) (high : Weyl.Test (1/20)) (boxes : Boxes.Checks)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1 + Relative.rate Q R M)) * quantum M ≤ defect Q R M :=
  relative_from_regions (from_checks small ⟨high.endpoint,low.endpoint⟩
    (of_box_checks boxes)).inputs hp hs

end CQC.Cover.Application
