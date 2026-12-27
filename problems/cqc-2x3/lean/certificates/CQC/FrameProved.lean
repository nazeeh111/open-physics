import CQC.FrameItinerary
import CQC.CostsProved
import CQC.MatrixEntry

/-! An exact pair of predicates on the concrete archive. -/
namespace CQC.Cover.Boxes.Recorded

def MatrixTests := Across itinerary Entry.Matrices
def DiskTests := Across itinerary Entry.Supports

theorem from_two (hm : MatrixTests) (hd : DiskTests) : Application.TileConditions :=
  two_tests itinerary_ok all_corners numerical_ok all_extra all_frame hm hd

#print axioms from_two
end CQC.Cover.Boxes.Recorded
