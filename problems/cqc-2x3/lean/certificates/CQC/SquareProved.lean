import CQC.SmallProved

/-! A stand-alone application of the ten small-square tests. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical CQC.Cover.Physical.Bloch

theorem ten_prices : SmallChecks := Square.all_cases

theorem small_region (x z : ℝ) (hx : 0 ≤ x) (hz : x ≤ z) (he : z ≤ 1/5) :
    Application.Regional (1/4000) x z :=
  Square.small x z hx hz he

end CQC.Cover.Weyl

#print axioms CQC.Cover.Weyl.ten_prices
#print axioms CQC.Cover.Weyl.small_region
