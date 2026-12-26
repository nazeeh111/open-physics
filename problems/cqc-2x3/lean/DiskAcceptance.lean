import CQC.VerticalEnclosures

noncomputable section
namespace CQC.DiskAudit
open CQC.Cover.Vertical Finset

example : K 0 0 = 7/100 ∧ W 0 0 = 7/100 := origin_exact

example (s t : ℝ) : kPolynomial s t 1 = (s+21/100*t)/5 := by
  norm_num [kPolynomial,convolution,Finset.sum_range_succ,c]
  ring

example (s t : ℝ) : wPolynomial s t 1 = (s+42/100*t)/5 := by
  norm_num [wPolynomial,convolution,Finset.sum_range_succ,c]
  ring

example : Minorant (1/2) (7/100) 0 := by
  have h := poly_minorant (s := 1/2) (t := 2) (by norm_num) (by norm_num) 1
  norm_num [partialSum,kPolynomial,wPolynomial,convolution,c] at h
  exact h

example : Safe 0 0 0 0 := .schur 0 le_rfl (by norm_num) (by norm_num) (by norm_num)

example (S : Shape) (u : ℝ) (h : 0 ≤ S.T u) : S.E u 1 ≤ S.E u (-1) := by
  simpa using Shape.reflect (S := S) (u := u) (y := -1) h

end CQC.DiskAudit

#print axioms CQC.Cover.Vertical.Shape.sufficient
#print axioms CQC.Cover.Vertical.Shape.contact_test
#print axioms CQC.Cover.Vertical.Shape.shift_test
#print axioms CQC.Cover.Vertical.Shape.far
#print axioms CQC.Cover.Vertical.Shape.far_scaled
#print axioms CQC.Cover.Vertical.Shape.move_right
#print axioms CQC.Cover.Vertical.poly_bounds
#print axioms CQC.Cover.Vertical.poly_minorant
#print axioms CQC.Cover.Vertical.origin_exact
