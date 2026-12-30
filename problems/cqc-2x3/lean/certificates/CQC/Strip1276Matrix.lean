import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1276. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1276 : Index.entry 1276 = rU01_0005 := rfl

theorem matrix1276 :
    MatrixExecution.run 1276 = true := by
  rw [MatrixExecution.run, sourceMatrix1276]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1276
