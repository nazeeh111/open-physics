import CQC.VerticalMoved
import CQC.VerticalCurvature

/-! Check both directions of a first difference, removable values
of second differences, and vanishing trial parameters. -/
noncomputable section
namespace CQC.ContactAudit
open CQC.Cover.Vertical CQC.Testing.Trial

example (s t : ℝ) : deltaX s t s 1 = 1/5 := by
  norm_num [deltaX,firstX,base_zero]

example (s t : ℝ) : deltaY s t t 1 = 21/250 := by
  norm_num [deltaY,firstY,base_zero,powerFirst,c]

example (s t : ℝ) : horizontal s t s 1 = 1/5 := by
  norm_num [horizontal,baseSecond,powerSecond,base_zero]

example (s t : ℝ) : verticalSecond s t t 1 = 21/500 := by
  norm_num [verticalSecond,baseSecond,powerSecond,base_zero,c]

example : d 0 = 1/3 ∧ e 0 = 0 := by norm_num [d,e]

example (n : ℕ) : ∃ m, partialSum (deltaX (1/4) (1/16) 0) n ≤ m ∧
    m ≤ partialSum (deltaX (1/4) (1/16) 0) n + truncError n (5/16) ∧
    W 0 (1/16)-W (1/4) (1/16)=(0-1/4)*m :=
  x_slope (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) n

example (n : ℕ) : ∃ m, partialSum (deltaY 0 0 (1/4)) n ≤ m ∧
    m ≤ partialSum (deltaY 0 0 (1/4)) n + truncError n (1/4) ∧
    W 0 (1/4)-W 0 0=(1/4-0)*m :=
  y_slope le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

end CQC.ContactAudit

#print axioms CQC.Cover.Vertical.curvature_enclosure
#print axioms CQC.Cover.Vertical.d_enclosure
#print axioms CQC.Cover.Vertical.first_differences
#print axioms CQC.Cover.Vertical.horizontal_lower
#print axioms CQC.Cover.Vertical.vertical_lower
#print axioms CQC.Cover.Vertical.Shape.truncated_near
#print axioms CQC.Cover.Vertical.Shape.truncated_shift
