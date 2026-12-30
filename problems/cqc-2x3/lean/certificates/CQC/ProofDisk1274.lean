import CQC.RowIntervals

namespace CQC.Cover.Boxes.Recorded.Concrete.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

theorem disk1274 : RowChecks.disk directions (1274 : Address) = true := by
  change (directions (1274 : Address)).run rU01_0003 = true
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.disk1274
