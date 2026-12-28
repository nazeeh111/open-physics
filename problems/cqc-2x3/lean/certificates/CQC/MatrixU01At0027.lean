import CQC.BlocksU01At0027Low
import CQC.BlocksU01At0027High

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayU01_0027
open CQC.Cover.Grid Recorded

theorem complete :
    tree.verify (fun s a b => runU rU01_0027 s (rU01_0027.leaf a b)) = true := by
  exact combine passedLow passedHigh

theorem through : rU01_0027.Throughout Entry.Matrices :=
  unrestricted_checked (by decide +kernel) rfl complete

#print axioms complete
#print axioms through

end CQC.Cover.Boxes.Enclose.ReplayU01_0027
