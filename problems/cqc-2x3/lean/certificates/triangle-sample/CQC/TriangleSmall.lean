import CQC.BlockTrial1
import CQC.JetTriangle

noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1
open CQC.Cover.Grid Fragments Output
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000


noncomputable def brokenLower (i j : Fin 7) : J :=
  if i = 2 ∧ j = 1 then J.integer 1 else 0
noncomputable def brokenUpper (i j : Fin 7) : J :=
  if i = 1 ∧ j = 2 then J.integer 1 else 0
noncomputable def bogusDiagonal (i j : Fin 7) : J :=
  if i = 5 ∧ j = 5 then J.integer 1 else 0

theorem probes :
    (∀ i j, Triangle.recover (fun _ _ => 0) (fun _ _ => 0) false i j = 0) ∧
    Triangle.recover brokenLower brokenLower true 2 1 ≠ brokenLower 2 1 ∧
    Triangle.recover brokenUpper brokenUpper false 1 2 ≠ brokenUpper 1 2 ∧
    Triangle.recover bogusDiagonal bogusDiagonal true 5 5 ≠ bogusDiagonal 5 5 := by
  decide +kernel

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1.probes
theorem upperN : ∀ i j,
    Triangle.recover (active rB01_0002 datum0 false) witnessN false i j = witnessN i j := by
  decide +kernel

theorem tableN : active rB01_0002 datum0 false = witnessN :=
  Triangle.restore rfl upperN

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1.tableN

end CQC.Cover.Boxes.Recorded.Concrete.Checked.BlockTrial1
