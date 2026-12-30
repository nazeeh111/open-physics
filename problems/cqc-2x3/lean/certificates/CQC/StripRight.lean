import CQC.StripSplit

namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 380000000

theorem upper1281 : halfTest rU01_0010 true
    (Enclose.Words.decode rU01_0010.kind (Enclose.Words.Archive.input 1281)) = true := by
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.upper1281
