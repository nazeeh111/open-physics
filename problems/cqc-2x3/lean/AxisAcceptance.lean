import CQC.AxisConclusion

/-! Check the exact matrix statements separately from their proofs.
The first two examples have no input certificates. -/
namespace CQC.Cover.Physical
open CQC.Entropy

example (Q R : Setting) (M : Mat AB) (hp : unbiased Q.first R.first) (hs : State M)
    (h : Boundary.mean (bornTable Q M) = 0 ∨ Boundary.mean (bornTable R M) = 0) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  apply fair_information hp hs
  rcases h with h|h <;> simp [smallMean,h]

example (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M)
    (h : Boundary.mean (bornTable Q M) = 0 ∨ Boundary.mean (bornTable R M) = 0) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  apply fair_classification hp hs
  rcases h with h|h <;> simp [smallMean,h]

example (inputs : Application.Inputs) (Q R : Setting) (M : Mat AB)
    (hp : paired Q R) (hs : State M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  classification_from_regions inputs hp hs

end CQC.Cover.Physical

#print axioms CQC.Entropy.FairEquality.fair_rigidity
#print axioms CQC.Cover.Physical.centered_ensemble
#print axioms CQC.Cover.Physical.Fair.joint_saturation
#print axioms CQC.Cover.Physical.fair_information
#print axioms CQC.Cover.Physical.fair_classification
#print axioms CQC.Cover.Physical.classification_from_regions
