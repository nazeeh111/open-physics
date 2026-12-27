import CQC.RawLifts

/-! Common expression after removing the powers of the smaller
mean from the three families. All data in these formulas are
unnormalized and no inverse of a trial height occurs. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Raw
open CQC.Cover.MomentBlock

def initial (L : Layout) (m : Data ℝ) (h μ ν P Y U v a : ℝ) :=
  h • squareForm (L 1) -
  (2:ℝ) • (μ • squareForm (L 1) + ν • crossForm (L 1) (L 3)) +
  (P • squareForm (L 0) + Y • crossForm (L 0) (L 2) + U • squareForm (L 2)) -
  (79/100:ℝ) • (Layout.liftForm L m.U +
    (v • Layout.liftForm L m.V + (2*a/3) • crossForm (L 0) (Layout.liftRow L m.j)))

def direction (L : Layout) (m : Data ℝ) (h μ ν p q s z d e r : ℝ) :=
  h • L 1 - (μ • L 1 + ν • L 3) - (p • L 0 + q • L 2) +
  (79/100*s) • ((-z*d*m.h) • L 0 + d • Layout.liftRow L m.j + e • Layout.liftRow L m.l) +
  (79/100/2:ℝ) • (r • Layout.prodRow L m.V + (2/3:ℝ) • Layout.firstRow L m.j)

theorem scale0 (L : Layout) (a b : ℝ) : Layout.scale L a b 0 = a • L 0 := by
  change (a^1*b^0) • L 0 = _
  rw [pow_one,pow_zero,mul_one]
theorem scale1 (L : Layout) (a b : ℝ) : Layout.scale L a b 1 = b • L 1 := by
  change (a^0*b^1) • L 1 = _
  rw [pow_one,pow_zero,one_mul]
theorem scale2 (L : Layout) (a b : ℝ) : Layout.scale L a b 2 = a^2 • L 2 := by
  change (a^2*b^0) • L 2 = _
  rw [pow_zero,mul_one]
theorem scale3 (L : Layout) (a b : ℝ) : Layout.scale L a b 3 = b^2 • L 3 := by
  change (a^0*b^2) • L 3 = _
  rw [pow_zero,one_mul]

end CQC.Cover.Boxes.Recorded.Raw
