import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1274. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1274 : Index.entry 1274 = rU01_0003 := rfl

theorem backward1274 :
    (directions 1274).back.run rU01_0003 true = true := by
  decide +kernel

theorem forward1274 :
    ((directions 1274).front.getD ⟨false,""⟩).run rU01_0003 false = true := by
  decide +kernel

theorem disk1274 : RowChecks.disk directions 1274 = true := by
  rw [RowChecks.disk, sourceDisk1274, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1274, forward1274⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1274
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1274
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1274
