import CQC.RowIntervals

namespace CQC.Cover.Boxes.Recorded.Concrete.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

theorem matrix1275 : MatrixExecution.run (1275 : Address) = true := by
  rw [MatrixExecution.correct]
  change Enclose.Words.test rU01_0004 (Enclose.Words.Archive.input (1275 : Address)) = true
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.matrix1275
