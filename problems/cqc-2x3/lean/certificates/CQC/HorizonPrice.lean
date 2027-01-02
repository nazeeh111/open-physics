import CQC.AnchorHorizon
import CQC.SharedMinimum

/-! Joint minimum for the fourteen simultaneous tests. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
set_option maxRecDepth 131072
set_option maxHeartbeats 900000000

theorem fourteen : (demand Anchor.Horizon.limits).length = 959 := by decide +kernel

theorem optimal_fourteen (n : ℕ) :
    (∃ s : List Address, s.toFinset.card ≤ n ∧
      Covered (Anchor.Path.Below Anchor.Horizon.limits) s) ↔ 959 ≤ n := by
  rw [← fourteen]
  apply shared
  · decide +kernel
  apply feasible (s := Anchor.Horizon.ids)
  exact fun _ _ hx ho h => Anchor.Horizon.member hx ho h

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.fourteen
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.optimal_fourteen
