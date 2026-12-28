import CQC.OrderedDisk
import CQC.DiskPairU01_0027

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

namespace CQC.Cover.Boxes.Recorded.Sweep.AtU01_0027

def address : Fin 1753 := 1298

theorem record_eq : Index.entry address = rU01_0027 := rfl

theorem pair_eq : Ordered.pair address = pairU01_0027 := rfl

theorem success : (Ordered.pair address).run (Index.entry address) = true := by
  rw [record_eq,pair_eq]
  exact pairU01_0027_ok

end CQC.Cover.Boxes.Recorded.Sweep.AtU01_0027
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0027.record_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0027.pair_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0027.success
