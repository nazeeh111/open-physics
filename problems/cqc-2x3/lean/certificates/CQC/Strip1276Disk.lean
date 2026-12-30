import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1276. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1276 : Index.entry 1276 = rU01_0005 := rfl

theorem backward1276 :
    (directions 1276).back.run rU01_0005 true = true := by
  decide +kernel

theorem forward1276 :
    ((directions 1276).front.getD ⟨false,""⟩).run rU01_0005 false = true := by
  decide +kernel

theorem disk1276 : RowChecks.disk directions 1276 = true := by
  rw [RowChecks.disk, sourceDisk1276, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1276, forward1276⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1276
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1276
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1276
