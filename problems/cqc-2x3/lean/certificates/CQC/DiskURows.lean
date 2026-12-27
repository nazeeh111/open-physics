import CQC.RecordU01
import CQC.FifthRow

namespace CQC.Cover.Boxes.Recorded.Sweep

set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

theorem uRows : Fifth.twoRows rU01_0001 = true := by decide +kernel

#print axioms uRows

end CQC.Cover.Boxes.Recorded.Sweep
