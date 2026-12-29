import CQC.RowIntervals

namespace CQC.Cover.Boxes.Recorded.Concrete.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

theorem disk1279 : RowChecks.disk directions (1279 : Address) = true := by
  change (directions (1279 : Address)).run rU01_0008 = true
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.disk1279
