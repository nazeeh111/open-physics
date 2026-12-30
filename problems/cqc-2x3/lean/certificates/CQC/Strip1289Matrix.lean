import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1289. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1289 : Index.entry 1289 = rU01_0018 := rfl

theorem matrix1289 :
    MatrixExecution.run 1289 = true := by
  rw [MatrixExecution.run, sourceMatrix1289]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1289
