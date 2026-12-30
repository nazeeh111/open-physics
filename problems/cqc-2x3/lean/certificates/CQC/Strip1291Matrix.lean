import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1291. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1291 : Index.entry 1291 = rU01_0020 := rfl

theorem matrix1291 :
    MatrixExecution.run 1291 = true := by
  rw [MatrixExecution.run, sourceMatrix1291]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1291
