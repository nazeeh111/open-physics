import CQC.StripSplit

namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

theorem lower1331 : halfTest rU01_0060 false recipe1331 = true := by
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.lower1331
