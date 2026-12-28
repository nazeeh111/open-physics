import CQC.BlocksB01At0073

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayB01_0073
open CQC.Cover.Grid

theorem passedHigh : passes large plan0.high = true := by
  decide +kernel

#print axioms passedHigh

end CQC.Cover.Boxes.Enclose.ReplayB01_0073
