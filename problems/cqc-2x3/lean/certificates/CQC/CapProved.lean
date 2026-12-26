import CQC.FinalH00
import CQC.FinalH01

/-! The two endpoint tests and the closed-disk estimate supply the cap
field of the all-rank information reduction. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical CQC.Cover.Physical.Bloch

theorem cap_tests : CapTests :=
  ⟨FinalH00.endpoint,FinalH01.endpoint⟩

theorem cap_region (x z : ℝ) (hx : 0 < x) (hz : x ≤ z)
    (hd : x^2 + z^2 < 1) (he : 1999/2000 ≤ z) :
    Application.Regional (1/500) x z :=
  cap_tests.region x z hx hz hd he

end CQC.Cover.Weyl

#print axioms CQC.Cover.Weyl.cap_tests
#print axioms CQC.Cover.Weyl.cap_region
