import CQC.StripLeft
import CQC.StripRight

namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private theorem sourceMatrix1281 : Index.entry 1281 = rU01_0010 := rfl

theorem matrix1281 : MatrixExecution.run 1281 = true := by
  rw [MatrixExecution.run,sourceMatrix1281,Output.test]
  exact combineHalves _ rfl lower1281 upper1281

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1281
