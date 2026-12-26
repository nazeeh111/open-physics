import CQC.ComparisonInputs

/-! Check the original conclusion with no assumption on either rank or on positivity
of any individual probability. Keep all four comparison inputs explicit. -/
noncomputable section
namespace CQC.ComparisonAudit
open CQC.Cover CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Application CQC.Entropy
open scoped Matrix ComplexOrder

example (ten : SmallChecks) (lo : Weyl.Test 0) (hi : Weyl.Test (1/20)) (tiles : Boxes.Checks)
    (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  (all_from_comparisons ten lo hi tiles hp hs).2.1

example (ten : SmallChecks) (lo : Weyl.Test 0) (hi : Weyl.Test (1/20)) (tiles : Boxes.Checks)
    (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  (all_from_comparisons ten lo hi tiles hp hs).2.2

end CQC.ComparisonAudit

#print axioms CQC.Cover.Boxes.At.regional
#print axioms CQC.Cover.Application.all_from_matrices
#print axioms CQC.Cover.Application.all_from_comparisons
#print axioms CQC.Cover.Application.relative_from_comparisons
