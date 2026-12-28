import CQC.AtDiskU01_0026
import CQC.AtDiskU01_0027

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep.AdjacentDisks

def indices : List Ordered.Address := [AtU01_0026.address, AtU01_0027.address]

theorem successes : Ordered.selected indices = true := by
  unfold Ordered.selected indices
  rw [List.all_cons, Bool.and_eq_true]
  refine ⟨AtU01_0026.success, ?_⟩
  rw [List.all_cons, Bool.and_eq_true]
  refine ⟨AtU01_0027.success, ?_⟩
  rfl

theorem remaining : (∀ i, (Ordered.pair i).run (Index.entry i) = true) ↔
    ∀ i, i ∉ indices → (Ordered.pair i).run (Index.entry i) = true :=
  Ordered.remaining successes

end CQC.Cover.Boxes.Recorded.Sweep.AdjacentDisks
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AdjacentDisks.successes
#print axioms CQC.Cover.Boxes.Recorded.Sweep.AdjacentDisks.remaining
