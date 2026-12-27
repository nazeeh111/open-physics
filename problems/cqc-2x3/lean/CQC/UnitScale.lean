import CQC.RawPlan
import CQC.UnitPlan

/-! The bounded and two reverse trials in a common form. The
identities are polynomial after cancellation of the positive
height. In particular the reverse identities also hold at x = 0. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Raw
open CQC.Cover.MomentBlock CQC.Testing.Trial

variable (L : Layout) {m : Data ℝ} (hm : 0 < m.h)
include hm

theorem ordinary_initial (f : Scores) (z : ℝ) :
    (create m 1 f).initialForm L 1 1 z =
    initial L m m.h f.μ f.ν f.P₂ f.P₃ f.P₄ z z := by
  rw [start_eq L hm]
  simp only [start,initial,twist,scale_one]
  module

theorem ordinary_direction (f : Scores) (x z : ℝ) :
    (create m 1 f).trialRow L 1 1 x z =
    direction L m m.h f.μ f.ν f.p₁ f.p₂ x z (d z) (e z) 1 := by
  rw [part_eq L hm]
  simp only [part,direction,odd,scale_one]
  module

theorem reverse_initial (x z b μ ν P Y U : ℝ) :
    (create m x (reverseScores x z m.h b μ ν P Y U)).initialForm L 1 x x =
    x^2 • initial L m m.h μ (x*ν) P Y U x 1 := by
  rw [start_eq L hm]
  simp only [start,initial,reverseScores,twist,scale0,scale1,scale2,scale3,
    square_scale,cross_first,cross_scale]
  module

theorem reverse_direction (x z b μ ν P Y U : ℝ) :
    (create m x (reverseScores x z m.h b μ ν P Y U)).trialRow L 1 x z x =
    x • direction L m m.h μ (x*ν) (z*(b+m.h*Vertical.W (z^2) (x^2))) b
      z 1 (d x) (e x) x := by
  rw [part_eq L hm]
  simp only [part,direction,reverseScores,odd,scale0,scale1,scale2,scale3]
  module

end CQC.Cover.Boxes.Recorded.Raw
