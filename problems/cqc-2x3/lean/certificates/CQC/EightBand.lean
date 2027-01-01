import CQC.StripUnion

/-! Joining adjacent closed rectangles. The interval proof supplies the
eight new rows. Numerals in a Band are in units of one hundred millionth. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.EightBand
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

theorem cover (s : Segment 1307 1315) : Band 8000000 12000000 25000000 40000000 := by
  have b1306 := Combined.tile1306 Combined.complete
  have b1307 : Band 8000000 12000000 26250000 27500000 :=
    Band.of_row 1307 (s 1307 (by decide) (by decide))
  have b1308 : Band 8000000 12000000 27500000 28750000 :=
    Band.of_row 1308 (s 1308 (by decide) (by decide))
  have b1309 : Band 8000000 12000000 28750000 30000000 :=
    Band.of_row 1309 (s 1309 (by decide) (by decide))
  have b1310 : Band 8000000 12000000 30000000 31250000 :=
    Band.of_row 1310 (s 1310 (by decide) (by decide))
  have b1311 : Band 8000000 12000000 31250000 32500000 :=
    Band.of_row 1311 (s 1311 (by decide) (by decide))
  have b1312 : Band 8000000 12000000 32500000 35000000 :=
    Band.of_row 1312 (s 1312 (by decide) (by decide))
  have b1313 : Band 8000000 12000000 35000000 37500000 :=
    Band.of_row 1313 (s 1313 (by decide) (by decide))
  have b1314 : Band 8000000 12000000 37500000 40000000 :=
    Band.of_row 1314 (s 1314 (by decide) (by decide))
  exact (b1306.above ((b1307.above b1308).above (b1309.above b1310))).above
    ((b1311.above b1312).above (b1313.above b1314))

theorem relative (s : Segment 1307 1315) {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (2/25) (3/25))
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (2/5)) :
    21/1562500000021 * quantum M ≤ defect Q R M := by
  have x : smallMean Q R M ∈ Set.Icc (Geometry.coord 8000000) (Geometry.coord 12000000) := by
    norm_num [Geometry.coord] at hx ⊢
    exact hx
  have z : largeMean Q R M ∈ Set.Icc (Geometry.coord 25000000) (Geometry.coord 40000000) := by
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  have h := (cover s).information hp hs x z (by norm_num : (0:ℝ) ≤ 2/25)
    (by norm_num : (2:ℝ)/5 ≤ 1) hx.1 hz.2
  norm_num at h ⊢
  exact h

end CQC.Cover.Boxes.Recorded.Concrete.EightBand
#print axioms CQC.Cover.Boxes.Recorded.Concrete.EightBand.cover
#print axioms CQC.Cover.Boxes.Recorded.Concrete.EightBand.relative
