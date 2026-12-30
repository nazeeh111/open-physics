import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1288. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1288 : Index.entry 1288 = rU01_0017 := rfl

theorem backward1288 :
    (directions 1288).back.run rU01_0017 true = true := by
  decide +kernel

theorem forward1288 :
    ((directions 1288).front.getD ⟨false,""⟩).run rU01_0017 false = true := by
  decide +kernel

theorem disk1288 : RowChecks.disk directions 1288 = true := by
  rw [RowChecks.disk, sourceDisk1288, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1288, forward1288⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1288
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1288
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1288
