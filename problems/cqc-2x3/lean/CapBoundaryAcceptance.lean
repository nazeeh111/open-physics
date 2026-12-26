import CQC.CapClassification
import CQC.WeylCap

/-! Confirm the exact threshold, arbitrary rank and the equality interface
with the two endpoint comparisons made explicit. The regenerated
proof in certificates/CQC/ClosedCapProved.lean supplies them. -/
noncomputable section
namespace CQC.CapAudit
open CQC.Cover CQC.Cover.Physical CQC.Cover.Application CQC.Entropy
open scoped Matrix ComplexOrder

example (low : Weyl.Test 0) (high : Weyl.Test (1/20))
    (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M)
    (hz : largeMean Q R M = 1999/2000) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  Cap.inequality (Weyl.physical_cap low high) (by norm_num) hp hs hz.ge

example (low : Weyl.Test 0) (high : Weyl.Test (1/20))
    (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M)
    (hz : 1999/2000 ≤ largeMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  Cap.classification (Weyl.physical_cap low high) (by norm_num) hp hs hz

end CQC.CapAudit

#print axioms CQC.Cover.Application.Cap.rotate_up
#print axioms CQC.Cover.Application.Cap.quantitative
#print axioms CQC.Cover.Application.Cap.inequality
#print axioms CQC.Cover.Application.Cap.classification
