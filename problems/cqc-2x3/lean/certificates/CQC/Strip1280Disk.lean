import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1280. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1280 : Index.entry 1280 = rU01_0009 := rfl

theorem backward1280 :
    (directions 1280).back.run rU01_0009 true = true := by
  decide +kernel

theorem forward1280 :
    ((directions 1280).front.getD ⟨false,""⟩).run rU01_0009 false = true := by
  decide +kernel

theorem disk1280 : RowChecks.disk directions 1280 = true := by
  rw [RowChecks.disk, sourceDisk1280, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1280, forward1280⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1280
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1280
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1280
