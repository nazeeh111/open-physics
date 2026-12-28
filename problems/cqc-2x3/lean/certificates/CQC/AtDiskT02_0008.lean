import CQC.OrderedDisk
import CQC.DiskPairT02_0008

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

namespace CQC.Cover.Boxes.Recorded.Sweep.AtT02_0008

def address : Fin 1753 := 1023

theorem record_eq : Index.entry address = rT02_0008 := rfl

theorem pair_eq : Ordered.pair address = pairT02_0008 := rfl

theorem success : (Ordered.pair address).run (Index.entry address) = true := by
  rw [record_eq,pair_eq]
  exact pairT02_0008_ok

end CQC.Cover.Boxes.Recorded.Sweep.AtT02_0008
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtT02_0008.record_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtT02_0008.pair_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AtT02_0008.success
