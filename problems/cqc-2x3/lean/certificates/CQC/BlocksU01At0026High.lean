import CQC.BlocksU01At0026

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayU01_0026
open CQC.Cover.Grid

theorem passedHigh : passes large plan0.high = true := by
  decide +kernel

#print axioms passedHigh

end CQC.Cover.Boxes.Enclose.ReplayU01_0026
