import CQC.OrderedDisk
import CQC.DiskPairB01_0073

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

namespace CQC.Cover.Boxes.Recorded.Sweep.AtB01_0073

def address : Fin 1753 := 72

theorem record_eq : Index.entry address = rB01_0073 := rfl

theorem pair_eq : Ordered.pair address = pairB01_0073 := rfl

theorem success : (Ordered.pair address).run (Index.entry address) = true := by
  rw [record_eq,pair_eq]
  exact pairB01_0073_ok

end CQC.Cover.Boxes.Recorded.Sweep.AtB01_0073
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtB01_0073.record_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtB01_0073.pair_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtB01_0073.success
