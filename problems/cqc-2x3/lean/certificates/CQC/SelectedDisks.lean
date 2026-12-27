import CQC.AtDiskB01_0073
import CQC.AtDiskU01_0011

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep.Selection

def indices : List Ordered.Address := [AtB01_0073.address, AtU01_0011.address]

theorem successes : Ordered.selected indices = true := by
  unfold Ordered.selected indices
  rw [List.all_cons, Bool.and_eq_true]
  refine ⟨AtB01_0073.success, ?_⟩
  rw [List.all_cons, Bool.and_eq_true]
  refine ⟨AtU01_0011.success, ?_⟩
  rfl

theorem remaining : (∀ i, (Ordered.pair i).run (Index.entry i) = true) ↔
    ∀ i, i ∉ indices → (Ordered.pair i).run (Index.entry i) = true :=
  Ordered.remaining successes

end CQC.Cover.Boxes.Recorded.Sweep.Selection
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Selection.successes
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Selection.remaining
