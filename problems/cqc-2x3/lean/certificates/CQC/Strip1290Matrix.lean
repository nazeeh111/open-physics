import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1290. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1290 : Index.entry 1290 = rU01_0019 := rfl

theorem matrix1290 :
    MatrixExecution.run 1290 = true := by
  rw [MatrixExecution.run, sourceMatrix1290]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1290
