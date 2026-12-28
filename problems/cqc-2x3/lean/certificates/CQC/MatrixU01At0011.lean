import CQC.RecordU01
import CQC.BoundCheckU

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayU01_0011
open CQC.Cover.Grid Recorded

def order {n : ℕ} (l : List (Fin n)) : List (Elimination.Pivot (Fin n)) :=
  l.map (fun i => ⟨i,fun _ _ => false⟩)

def plan0 : Steps 5 8 :=
  ⟨4,8,8,8,fun _ _ => order [4,2,1,3,0],
    ![![order [7,5,2,6,1,0,4,3],order [7,5,2,6,0,3,1,4],order [0,5,2,6,1,7,3,4]],
    ![order [7,5,2,6,1,0,3,4],order [7,5,2,6,0,3,1,4],order [0,5,2,6,7,1,3,4]],
    ![order [7,5,6,2,1,4,3,0],order [7,5,6,2,0,3,1,4],order [0,5,6,2,1,7,4,3]]]⟩

def tree : Cuts (Steps 5 8) := (.leaf plan0)

theorem complete :
    tree.verify (fun s a b => runU rU01_0011 s (rU01_0011.leaf a b)) = true := by
  decide +kernel

theorem through : rU01_0011.Throughout Entry.Matrices :=
  unrestricted_checked (by decide +kernel) rfl complete

#print axioms complete
#print axioms through

end CQC.Cover.Boxes.Enclose.ReplayU01_0011
