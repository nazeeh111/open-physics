import CQC.BlocksB01At0073

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayB01_0073
open CQC.Cover.Grid

theorem passedLow : passes small plan0.low = true := by
  decide +kernel

#print axioms passedLow

end CQC.Cover.Boxes.Enclose.ReplayB01_0073
