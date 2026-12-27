import CQC.OrderedDisk
import CQC.DiskPairU01_0011

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

namespace CQC.Cover.Boxes.Recorded.Sweep.AtU01_0011

def address : Fin 1753 := 1282

theorem record_eq : Index.entry address = rU01_0011 := rfl

theorem pair_eq : Ordered.pair address = pairU01_0011 := rfl

theorem success : (Ordered.pair address).run (Index.entry address) = true := by
  rw [record_eq,pair_eq]
  exact pairU01_0011_ok

end CQC.Cover.Boxes.Recorded.Sweep.AtU01_0011
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0011.record_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0011.pair_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0011.success
