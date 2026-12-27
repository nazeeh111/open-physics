import CQC.AffineItinerary
import CQC.CornerResidual

/-! All corner inequalities are proved during compilation of
the generated files. This implication still requires non-affine
scalar inequalities for the real points in the listed rectangles. -/
namespace CQC.Cover.Boxes.Recorded

def Residual := ∀ s ∈ itinerary, ∀ r ∈ s.entries, r.Needs

theorem of_residual (h : Residual) : Application.TileConditions :=
  restricted itinerary_ok all_corners h

#print axioms of_residual
end CQC.Cover.Boxes.Recorded
