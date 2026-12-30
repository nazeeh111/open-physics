import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1279. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1279 : Index.entry 1279 = rU01_0008 := rfl

theorem backward1279 :
    (directions 1279).back.run rU01_0008 true = true := by
  decide +kernel

theorem forward1279 :
    ((directions 1279).front.getD ⟨false,""⟩).run rU01_0008 false = true := by
  decide +kernel

theorem disk1279 : RowChecks.disk directions 1279 = true := by
  rw [RowChecks.disk, sourceDisk1279, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1279, forward1279⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1279
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1279
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1279
