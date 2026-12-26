import CQC.TileItinerary
import CQC.TileExact

/-! Concrete reduction using the original 250 geometric slices and
the data attached to each indexed rectangle. The scalar inequalities
over the rectangles remain a premise. -/
namespace CQC.Cover.Boxes.Recorded

def Remaining := ∀ s ∈ itinerary, ∀ r ∈ s.entries, r.Verified

theorem of_recorded (h : Remaining) : Application.TileConditions :=
  tile_conditions itinerary_ok h

#print axioms of_recorded
end CQC.Cover.Boxes.Recorded
