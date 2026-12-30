import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1279. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1279 : Index.entry 1279 = rU01_0008 := rfl

theorem matrix1279 :
    MatrixExecution.run 1279 = true := by
  rw [MatrixExecution.run, sourceMatrix1279]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1279
