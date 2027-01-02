import CQC.BlockTrial1
import CQC.JetTriangle

noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1
open CQC.Cover.Grid Fragments Output
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

theorem upperD : ∀ i j,
    Triangle.recover (active rB01_0002 datum0 true) witnessD true i j = witnessD i j := by
  decide +kernel

theorem tableD : active rB01_0002 datum0 true = witnessD :=
  Triangle.restore rfl upperD

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1.tableD

end CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1
