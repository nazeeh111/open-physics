import CQC.DiskCells
import CQC.RecordU01

set_option maxHeartbeats 300000000
set_option maxRecDepth 32768
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic

def uFront : Cell Ticket :=
  .line (.line (.leaf ⟨8,.relative ⟨2199023255552,8796093022208,4947802324992,0,1,615726511554,0,0,0⟩⟩)
  (.line (.leaf ⟨8,.relative ⟨549755813888,2199023255552,1236950581248,0,1,615726511554,0,0,0⟩⟩)
  (.line (.leaf ⟨8,.relative ⟨137438953472,549755813888,309237645312,0,1,615726511554,0,0,0⟩⟩)
  (.line (.leaf ⟨8,.relative ⟨34359738368,137438953472,77309411328,0,1,615726511554,0,0,0⟩⟩)
  (.leaf ⟨8,.near 1271310319632 5⟩)))))
  (.line (.line (.line (.line (.leaf ⟨8,.near 1271310319632 5⟩)
  (.leaf ⟨8,.relative ⟨34359738368,137438953472,77309411328,0,1,615726511554,0,0,0⟩⟩))
  (.leaf ⟨8,.relative ⟨137438953472,549755813888,309237645312,0,1,615726511554,0,0,0⟩⟩))
  (.leaf ⟨8,.relative ⟨549755813888,2199023255552,1236950581248,0,1,615726511554,0,0,0⟩⟩))
  (.leaf ⟨8,.relative ⟨2199023255552,8796093022208,4947802324992,0,1,615726511554,0,0,0⟩⟩))

theorem uFront_pass :
    Cell.test rU01_0001 false uFront = true := by
  decide +kernel

#print axioms uFront_pass

end CQC.Cover.Boxes.Recorded.Sweep
