import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1277. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1277 : Index.entry 1277 = rU01_0006 := rfl

theorem backward1277 :
    (directions 1277).back.run rU01_0006 true = true := by
  decide +kernel

theorem forward1277 :
    ((directions 1277).front.getD ⟨false,""⟩).run rU01_0006 false = true := by
  decide +kernel

theorem disk1277 : RowChecks.disk directions 1277 = true := by
  rw [RowChecks.disk, sourceDisk1277, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1277, forward1277⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1277
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1277
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1277
