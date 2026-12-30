import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1289. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1289 : Index.entry 1289 = rU01_0018 := rfl

theorem backward1289 :
    (directions 1289).back.run rU01_0018 true = true := by
  decide +kernel

theorem forward1289 :
    ((directions 1289).front.getD ⟨false,""⟩).run rU01_0018 false = true := by
  decide +kernel

theorem disk1289 : RowChecks.disk directions 1289 = true := by
  rw [RowChecks.disk, sourceDisk1289, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1289, forward1289⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1289
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1289
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1289
