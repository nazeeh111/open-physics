import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1306. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1306 : Index.entry 1306 = rU01_0035 := rfl

theorem backward1306 :
    (directions 1306).back.run rU01_0035 true = true := by
  decide +kernel

theorem forward1306 :
    ((directions 1306).front.getD ⟨false,""⟩).run rU01_0035 false = true := by
  decide +kernel

theorem disk1306 : RowChecks.disk directions 1306 = true := by
  rw [RowChecks.disk, sourceDisk1306, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1306, forward1306⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1306
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1306
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1306
