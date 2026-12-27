import CQC.FifthItinerary
import CQC.AffineItinerary
import CQC.FifthRest

/-! The concrete reduction after checking all moment inequalities. -/
namespace CQC.Cover.Boxes.Recorded

theorem numerical_ok : ∀ s ∈ itinerary, ∀ r ∈ s.entries, numerical r = true := by
  intro s hs r hr
  unfold numerical
  split
  next h => exact all_rows s hs r hr h
  rfl

def PointTests := ∀ s ∈ itinerary, ∀ r ∈ s.entries, r.ContinuousTests

theorem of_point_tests (h : PointTests) : Application.TileConditions :=
  after_moments itinerary_ok all_corners numerical_ok h

#print axioms numerical_ok
#print axioms of_point_tests

end CQC.Cover.Boxes.Recorded
