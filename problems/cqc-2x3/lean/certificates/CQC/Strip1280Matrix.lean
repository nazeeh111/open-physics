import CQC.ArchiveTable
import CQC.RecordU01

/-! Direct kernel evaluation of the archived matrix test at address 1280. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

private theorem sourceMatrix1280 : Index.entry 1280 = rU01_0009 := rfl

theorem matrix1280 :
    MatrixExecution.run 1280 = true := by
  rw [MatrixExecution.run, sourceMatrix1280]
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1280
