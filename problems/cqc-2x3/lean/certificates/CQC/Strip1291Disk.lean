import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1291. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1291 : Index.entry 1291 = rU01_0020 := rfl

theorem backward1291 :
    (directions 1291).back.run rU01_0020 true = true := by
  decide +kernel

theorem forward1291 :
    ((directions 1291).front.getD ⟨false,""⟩).run rU01_0020 false = true := by
  decide +kernel

theorem disk1291 : RowChecks.disk directions 1291 = true := by
  rw [RowChecks.disk, sourceDisk1291, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1291, forward1291⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1291
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1291
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1291
