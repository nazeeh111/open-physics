import CQC.RecordU01
import CQC.BoundCheckU

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayU01_0001
open CQC.Cover.Grid Recorded

def order {n : ℕ} (l : List (Fin n)) : List (Elimination.Pivot (Fin n)) :=
  l.map (fun i => ⟨i,fun _ _ => false⟩)

def plan0 : Steps 5 8 :=
  ⟨2,4,4,4,fun _ _ => order [4,2,1,3,0],
    fun _ _ => order [7,5,2,6,1,0,3,4]⟩

def tree : Cuts (Steps 5 8) := (.leaf plan0)

theorem complete :
    tree.verify (fun s a b => runU rU01_0001 s (rU01_0001.leaf a b)) = true := by
  decide +kernel

theorem through : rU01_0001.Throughout Entry.Matrices :=
  unrestricted_checked (by decide +kernel) rfl complete

#print axioms complete
#print axioms through

end CQC.Cover.Boxes.Enclose.ReplayU01_0001
