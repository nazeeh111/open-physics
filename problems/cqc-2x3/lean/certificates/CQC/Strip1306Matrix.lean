import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1306. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1306 : Index.entry 1306 = rU01_0035 := rfl

theorem matrix1306 :
    MatrixExecution.run 1306 = true := by
  rw [MatrixExecution.run, sourceMatrix1306]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1306
