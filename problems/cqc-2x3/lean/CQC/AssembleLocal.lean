import CQC.AssembleLayout
import CQC.AssembleScores
import CQC.BoxTail

/-! The localizing polynomial, the two Jordan terms and their
coefficients in the bounded and rescaled comparisons. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

namespace Layout

def bandCost (L : Layout) (x : ℝ) :=
  (1-x^2) • squareForm (L 0) - (2*x) • crossForm (L 0) (L 2) - squareForm (L 2)

def spentForm (L : Layout) (x z : ℝ) :=
  squareForm (L 4) + allowance x z • squareForm (L 0)

def recoveredForm (L : Layout) (x z : ℝ) :=
  allowance x z • squareForm (L 0) + squareForm (x • L 4 + L 5)

def expenseForm (L : Layout) (z β ξ τ : ℝ) :=
  (3/2*ξ) • squareForm (L 1) - β • squareForm (L 4) - τ • bandCost (flip L) z

def refundForm (L : Layout) (z β ξ : ℝ) :=
  β • squareForm (z • L 4 + L 6) - (3/2*ξ) • squareForm (L 1)

variable {L : Layout} {Z : Fin 7 → Mat B} {U V : Mat B} (C : Mat B)

theorem Reads.left (h : Reads L Z U V) :
    Price.linear Z (L 5) = symmProd U (symmProd U V) := h 5

theorem Reads.right (h : Reads L Z U V) :
    Price.linear Z (L 6) = symmProd V (symmProd U V) := h 6

theorem Reads.band (h : Reads L Z U V) (x : ℝ) :
    Price.pairSum (Price.second C) Z (bandCost L x) = localize C U x := by
  simp only [bandCost,pair_minus,pair_scale,pair_square _ _ (Price.second_form C),
    pair_cross _ _ _ (Price.second_form C),h.first,h.first_sq,Price.second_diag,
    localize_expand]

theorem Reads.expense (h : Reads L Z U V) (z β ξ τ : ℝ) :
    Price.pairSum (Price.second C) Z (expenseForm L z β ξ τ) =
    Boxes.expense C U V z β ξ τ := by
  simp only [expenseForm,pair_minus,pair_scale,pair_square _ _ (Price.second_form C),
    h.second,h.product,Price.second_diag,h.flip.band,Boxes.expense]

theorem Reads.refund (h : Reads L Z U V) (z β ξ : ℝ) :
    Price.pairSum (bil C) Z (refundForm L z β ξ) = Boxes.refund C U V z β ξ := by
  simp only [refundForm,pair_minus,pair_scale,pair_square _ _ (Price.gamma_form C),
    lin_plus,lin_scale,h.product,h.right,h.second,Price.gamma_diag,Boxes.refund]

variable {D F : Readout}

theorem Reads.spent (h : Reads L Z D.op F.op) (x z : ℝ) :
    Price.pairSum (Price.second C) Z (spentForm L x z) = Boxes.spent C D F x z := by
  simp only [spentForm,pair_plus,pair_scale,pair_square _ _ (Price.second_form C),
    h.first,h.product,Price.second_diag,Boxes.spent,mixed]

theorem Reads.recovered (h : Reads L Z D.op F.op) (x z : ℝ) :
    Price.pairSum (bil C) Z (recoveredForm L x z) = Boxes.recovered C D F x z := by
  simp only [recoveredForm,pair_plus,pair_scale,pair_square _ _ (Price.gamma_form C),
    lin_plus,lin_scale,h.first,h.product,h.left,Price.gamma_diag,Boxes.recovered,mixed]

end Layout
end CQC.Cover.Boxes
