import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived disk test at address 1331. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceDisk1331 : Index.entry 1331 = rU01_0060 := rfl

theorem backward1331 :
    (directions 1331).back.run rU01_0060 true = true := by
  decide +kernel

theorem forward1331 :
    ((directions 1331).front.getD ⟨false,""⟩).run rU01_0060 false = true := by
  decide +kernel

theorem disk1331 : RowChecks.disk directions 1331 = true := by
  rw [RowChecks.disk, sourceDisk1331, Sweep.PairProof.run, Bool.and_eq_true]
  exact ⟨backward1331, forward1331⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.backward1331
#print axioms CQC.Cover.Boxes.Recorded.Concrete.forward1331
#print axioms CQC.Cover.Boxes.Recorded.Concrete.disk1331
