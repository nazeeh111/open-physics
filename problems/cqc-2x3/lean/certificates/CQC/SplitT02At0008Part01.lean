import CQC.SplitT02At0008

set_option maxHeartbeats 900000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

namespace SubT02_0008

theorem passed01 : segment part01 I.zeroOne (I.sym unit).lastHalf.firstHalf = true := by
  unfold segment
  rw [← Refined.equivalent _ _ _ _ _ _ 159]
  decide +kernel

#print axioms passed01

end SubT02_0008
end CQC.Cover.Boxes.Recorded.Sweep
