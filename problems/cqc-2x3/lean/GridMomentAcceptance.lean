import CQC.TileMomentSample

/-! The concrete pair of signed moment inequalities and an altered
diagonal which must be rejected. -/
namespace CQC.MomentAudit
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Sample CQC.Cover.Grid

example : certifies enclosure order = true := accepted
example : trial.Moments := moments
example :
    certifies { enclosure with U := fun i j =>
      if i = 0 ∧ j = 0 then I.point (-unit) else enclosure.U i j } order = false := altered

end CQC.MomentAudit

#print axioms CQC.Cover.MomentBlock.signed
#print axioms CQC.Cover.MomentBlock.verify
#print axioms CQC.Cover.MomentBlock.Sample.accepted
#print axioms CQC.Cover.MomentBlock.Sample.moments
#print axioms CQC.Cover.MomentBlock.Sample.altered
