import CQC.RowIntervals

namespace CQC.Cover.Boxes.Recorded.Concrete.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

theorem disk1278 : RowChecks.disk directions (1278 : Address) = true := by
  change (directions (1278 : Address)).run rU01_0007 = true
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.disk1278
