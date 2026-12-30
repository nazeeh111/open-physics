import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1278. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1278 : Index.entry 1278 = rU01_0007 := rfl

theorem matrix1278 :
    MatrixExecution.run 1278 = true := by
  rw [MatrixExecution.run, sourceMatrix1278]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1278
