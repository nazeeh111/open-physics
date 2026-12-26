import CQC.FixedChecks

/-! Explicit hypotheses of the all-state reduction. -/
noncomputable section
namespace CQC.CheckAudit
open CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Application CQC.Entropy
open scoped Matrix ComplexOrder

example (ten : SmallChecks) (zero : endpoint 0) (high : endpoint (1/20))
    (tiles : BoxBounds) (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  (all_from_checks ten ⟨high,zero⟩ tiles hp hs).2.1

example (ten : SmallChecks) (zero : endpoint 0) (high : endpoint (1/20))
    (tiles : BoxBounds) (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  (all_from_checks ten ⟨high,zero⟩ tiles hp hs).2.2

end CQC.CheckAudit

#print axioms CQC.Cover.Application.from_checks
#print axioms CQC.Cover.Application.all_from_checks
