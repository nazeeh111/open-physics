import CQC.BlocksB01At0073Low
import CQC.BlocksB01At0073High

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayB01_0073
open CQC.Cover.Grid Recorded

theorem complete :
    tree.verify (fun s a b => runB rB01_0073 s (rB01_0073.leaf a b)) = true := by
  exact combine passedLow passedHigh

theorem through : rB01_0073.Throughout Entry.Matrices :=
  bounded_checked (by decide +kernel) rfl complete

#print axioms complete
#print axioms through

end CQC.Cover.Boxes.Enclose.ReplayB01_0073
