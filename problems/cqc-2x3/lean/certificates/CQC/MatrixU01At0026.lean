import CQC.BlocksU01At0026Low
import CQC.BlocksU01At0026High

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayU01_0026
open CQC.Cover.Grid Recorded

theorem complete :
    tree.verify (fun s a b => runU rU01_0026 s (rU01_0026.leaf a b)) = true := by
  exact combine passedLow passedHigh

theorem through : rU01_0026.Throughout Entry.Matrices :=
  unrestricted_checked (by decide +kernel) rfl complete

#print axioms complete
#print axioms through

end CQC.Cover.Boxes.Enclose.ReplayU01_0026
