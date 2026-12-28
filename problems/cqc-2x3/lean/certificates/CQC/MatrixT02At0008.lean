import CQC.RecordT02
import CQC.BoundCheckT

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayT02_0008
open CQC.Cover.Grid Recorded

def order {n : ℕ} (l : List (Fin n)) : List (Elimination.Pivot (Fin n)) :=
  l.map (fun i => ⟨i,fun _ _ => false⟩)

def plan0 : Steps 4 6 :=
  ⟨8,0,0,151,fun _ _ => order [1,2,0,3],
    fun _ _ => order [1,0,2,5,3,4]⟩

def tree : Cuts (Steps 4 6) := (.leaf plan0)

theorem complete :
    tree.verify (fun s a b => runT rT02_0008 s (rT02_0008.leaf a b)) = true := by
  decide +kernel

theorem through : rT02_0008.Throughout Entry.Matrices :=
  tail_checked rfl complete

#print axioms complete
#print axioms through

end CQC.Cover.Boxes.Enclose.ReplayT02_0008
