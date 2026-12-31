import CQC.RowIntervals

namespace CQC.Cover.Boxes.Recorded.Concrete.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

theorem matrix1299 : MatrixExecution.run (1299 : Address) = true := by
  rw [MatrixExecution.correct]
  change Enclose.Words.test rU01_0028 (Enclose.Words.Archive.input (1299 : Address)) = true
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.matrix1299
