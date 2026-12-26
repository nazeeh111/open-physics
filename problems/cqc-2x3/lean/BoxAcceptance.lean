import CQC.BoxUnrestricted
import CQC.BoxBounded
import CQC.BoxTail
import CQC.ScaleSum

/-! Exercise the change of scale at the pivot and on both sides.
The proof for a singular moment matrix avoids division by its
first diagonal entry. -/
noncomputable section
namespace CQC.BoxAudit
open CQC.Cover CQC.Cover.Boxes

private def origin : Pivot 0 0 := Pivot.exactPivot le_rfl zero_lt_one
private def half : Pivot (1/2) 0 := Pivot.exactPivot (by norm_num) (by norm_num)

example : origin.factor 0 = 1 := by norm_num [origin,Pivot.factor,Pivot.exactPivot]
example : half.factor 0 = 1/2 := by norm_num [half,Pivot.factor,Pivot.exactPivot]
example : half.factor (1/2) = 1 := by norm_num [half,Pivot.factor,Pivot.exactPivot]
example : half.factor (7/8) = 4/5 := by norm_num [half,Pivot.factor,Pivot.exactPivot]

example (p q r : ℝ) (h : ∀ w : ℝ, 0 ≤ p+q*w+r*w^2) : 0 ≤ r := by
  have he := quadratic_cone (a := 0) (b := 0) (d := 1) h le_rfl zero_le_one (by norm_num)
  simpa only [zero_mul,one_mul,zero_add] using he

example : -1-(1/2:ℝ)-0 ≤ half.factor 0*(-1) ∧ half.factor 0*(-1) ≤ 1-(1/2:ℝ)+0 :=
  half.contains le_rfl zero_lt_one (by norm_num)

example : -1-(1/2:ℝ)-0 ≤ half.factor (7/8)*(-15/8) ∧
    half.factor (7/8)*(-15/8) ≤ 1-(1/2:ℝ)+0 :=
  half.contains (by norm_num) (by norm_num) (by norm_num)

end CQC.BoxAudit

#print axioms CQC.Cover.Price.compare
#print axioms CQC.Cover.Boxes.Certificate.nonnegative
#print axioms CQC.Cover.Boxes.Legal.norm_trace
#print axioms CQC.Cover.Boxes.bounded
#print axioms CQC.Cover.Boxes.unrestricted
#print axioms CQC.Cover.Boxes.tail
#print axioms CQC.Cover.Boxes.orientation
#print axioms CQC.Cover.Boxes.unbounded_transfer
#print axioms CQC.Cover.Boxes.Atom.certificate
