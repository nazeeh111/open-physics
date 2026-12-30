import CQC.StripLower
import CQC.StripUpper

namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private theorem sourceMatrix1331 : Index.entry 1331 = rU01_0060 := rfl

theorem matrix1331 : MatrixExecution.run 1331 = true := by
  rw [MatrixExecution.run,sourceMatrix1331,Output.test]
  exact combineHalves _ rfl lower1331 upper1331

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.matrix1331
