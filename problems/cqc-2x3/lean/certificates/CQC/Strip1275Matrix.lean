import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1275. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1275 : Index.entry 1275 = rU01_0004 := rfl

theorem matrix1275 :
    MatrixExecution.run 1275 = true := by
  rw [MatrixExecution.run, sourceMatrix1275]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1275
