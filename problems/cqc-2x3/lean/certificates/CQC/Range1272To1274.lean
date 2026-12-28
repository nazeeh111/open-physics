import CQC.RowIntervals
import CQC.FirstRow
import CQC.ProofMatrix1273
import CQC.ProofDisk1273

namespace CQC.Cover.Boxes.Recorded.Concrete.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem entry1272 : Segment 1272 1273 :=
  Segment.one (1272 : Address) First.row_ok

theorem entry1273 : Segment 1273 1274 :=
  Segment.pair (1273 : Address) matrix1273 disk1273

theorem range1272to1274 : Segment 1272 1274 :=
  (Segment.join entry1272 entry1273)

end CQC.Cover.Boxes.Recorded.Concrete.Checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.range1272to1274
