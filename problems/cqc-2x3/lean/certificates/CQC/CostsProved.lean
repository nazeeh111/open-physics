import CQC.CostItinerary
import CQC.MomentsProved

/-! Reduction to continuous matrix and disk inequalities with the
fixed archived inputs. The moment and auxiliary scalar checks have
no remaining premises. -/
namespace CQC.Cover.Boxes.Recorded

theorem after_costs (forms : Across itinerary Entry.Forms)
    (support : Across itinerary Entry.Supports) : Application.TileConditions :=
  forms_and_support itinerary_ok all_corners numerical_ok all_extra forms support

#print axioms after_costs
end CQC.Cover.Boxes.Recorded
