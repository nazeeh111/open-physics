import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1277. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1277 : Index.entry 1277 = rU01_0006 := rfl

theorem matrix1277 :
    MatrixExecution.run 1277 = true := by
  rw [MatrixExecution.run, sourceMatrix1277]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1277
