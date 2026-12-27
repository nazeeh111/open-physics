import CQC.TileRead

/-! Remove the credit from both main blocks algebraically. It
appears only as a diagonal correction in the first matrix. -/
noncomputable section
namespace CQC.Cover.Boxes.FreePlan

def stripped (q : FreePlan) (z : ℝ) :=
  q.A + Layout.expenseForm coord z q.β 0 q.τ - (9/4*q.κ) • squareForm (coord 0) -
    (1/100000000:ℝ) • reserveForm - q.atom.N

def enlarged (q : FreePlan) (z : ℝ) :=
  q.stripped z + (Layout.refundForm coord z q.β 0 - (2:ℝ) • crossForm (coord 1) q.G +
    (9/4*q.κ) • squareForm (coord 0)) + q.atom.D

theorem strip_eq (q : FreePlan) (x z : ℝ) :
    q.stripped z + (3/2*q.ξ) • squareForm (coord 1) =
    (q.system x z).E - (q.system x z).N := by
  simp only [stripped,system,Layout.expenseForm]
  module

theorem enlarge_eq (q : FreePlan) (x z : ℝ) :
    q.enlarged z =
    (q.system x z).E - (q.system x z).N + (q.system x z).F + (q.system x z).D := by
  simp only [enlarged,stripped,system,Layout.expenseForm,Layout.refundForm]
  module

end CQC.Cover.Boxes.FreePlan
