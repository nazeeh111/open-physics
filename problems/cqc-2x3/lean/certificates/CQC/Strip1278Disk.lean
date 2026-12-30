import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1278. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1278 : Index.entry 1278 = rU01_0007 := rfl

theorem backward1278 :
    (directions 1278).back.run rU01_0007 true = true := by
  decide +kernel

theorem forward1278 :
    ((directions 1278).front.getD ⟨false,""⟩).run rU01_0007 false = true := by
  decide +kernel

theorem disk1278 : RowChecks.disk directions 1278 = true := by
  rw [RowChecks.disk, sourceDisk1278, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1278, forward1278⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1278
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1278
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1278
