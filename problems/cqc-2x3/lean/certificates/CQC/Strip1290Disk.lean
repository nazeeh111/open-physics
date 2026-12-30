import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1290. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1290 : Index.entry 1290 = rU01_0019 := rfl

theorem backward1290 :
    (directions 1290).back.run rU01_0019 true = true := by
  decide +kernel

theorem forward1290 :
    ((directions 1290).front.getD ⟨false,""⟩).run rU01_0019 false = true := by
  decide +kernel

theorem disk1290 : RowChecks.disk directions 1290 = true := by
  rw [RowChecks.disk, sourceDisk1290, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1290, forward1290⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1290
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1290
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1290
