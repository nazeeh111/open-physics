import CQC.AnchorAdvance
import CQC.FullStaircase
import CQC.SharedMinimum

/-! Costs for the 13 simultaneous tests and for the full region.
The empty list, central triangle and repeated limits are tested first. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
set_option maxRecDepth 131072
set_option maxHeartbeats 900000000

theorem simple_cases :
    demand [] = [] ∧
    demand [(20000000,20000000)] = [] ∧
    (demand [(2000000,88800000)]).length = 67 ∧
    (demand [(2000000,88800000),(2000000,88800000)]).length = 67 := by
  decide +kernel

theorem thirteen : (demand Anchor.Advance.limits).length = 585 := by decide +kernel

theorem optimal_thirteen (n : ℕ) :
    (∃ s : List Address, s.toFinset.card ≤ n ∧
      Covered (Anchor.Path.Below Anchor.Advance.limits) s) ↔ 585 ≤ n := by
  rw [← thirteen]
  apply shared
  · decide +kernel
  apply feasible (s := Anchor.Advance.ids)
  exact fun _ _ hx ho h => Anchor.Advance.member hx ho h

theorem complete : (demand caps).length = 1753 := by decide +kernel

theorem optimal_complete (n : ℕ) :
    (∃ s : List Address, s.toFinset.card ≤ n ∧ Covered (Anchor.Path.Below caps) s) ↔
      1753 ≤ n := by
  have legal : ∀ p ∈ caps, 0 < p.1 ∧ p.1 ≤ p.2 :=
    fun p hp => ⟨(antichain.2.2.1 p hp).1,(antichain.2.2.1 p hp).2.1⟩
  have ok : Feasible (Anchor.Path.Below caps) :=
    fun _ _ hx ho h => (exact_domain hx ho).mpr h
  exact (shared legal ok n).trans (by rw [complete])

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.simple_cases
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.thirteen
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.optimal_thirteen
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.complete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.optimal_complete
