import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1275. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1275 : Index.entry 1275 = rU01_0004 := rfl

theorem backward1275 :
    (directions 1275).back.run rU01_0004 true = true := by
  decide +kernel

theorem forward1275 :
    ((directions 1275).front.getD ⟨false,""⟩).run rU01_0004 false = true := by
  decide +kernel

theorem disk1275 : RowChecks.disk directions 1275 = true := by
  rw [RowChecks.disk, sourceDisk1275, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1275, forward1275⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1275
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1275
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1275
