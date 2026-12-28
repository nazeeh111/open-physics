import CQC.OrderedDisk
import CQC.DiskPairU01_0026

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

namespace CQC.Cover.Boxes.Recorded.Sweep.AtU01_0026

def address : Fin 1753 := 1297

theorem record_eq : Index.entry address = rU01_0026 := rfl

theorem pair_eq : Ordered.pair address = pairU01_0026 := rfl

theorem success : (Ordered.pair address).run (Index.entry address) = true := by
  rw [record_eq,pair_eq]
  exact pairU01_0026_ok

end CQC.Cover.Boxes.Recorded.Sweep.AtU01_0026
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0026.record_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0026.pair_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtU01_0026.success
