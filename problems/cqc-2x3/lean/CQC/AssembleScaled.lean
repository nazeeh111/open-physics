import CQC.AssembleLocal
import CQC.AssemblePlan
import CQC.BoxUnrestricted

/-! The two changes of units needed in the scaled systems.
The seven coordinates refer throughout to the first score divided
by x and the unscaled second score. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def topRow (a f g : ℝ) := a • coord 0 + f • coord 1 + g • coord 4
def upperRow (a f g : ℝ) := topRow a f g + (a • coord 2 + f • coord 4 + g • coord 5)

theorem top_eval (U V : Mat B) (a f g : ℝ) :
    Price.linear (features U V) (topRow a f g) = top U V a f g := by
  have h := Layout.base U V
  simp only [topRow,lin_plus,lin_scale,h.first,h.second,h.product,top]

theorem upper_eval (U V : Mat B) (a f g : ℝ) :
    Price.linear (features U V) (upperRow a f g) =
      symmProd (U+1) (top U V a f g) := by
  have h := Layout.base U V
  simp only [upperRow,lin_plus,lin_scale,h.first_sq,h.product,h.left,top_eval]
  simp only [top,symmProd,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  module

variable {x z : ℝ} {D F : Readout}

theorem reverse_column (u : Plan) (hs : u.W₁ 2 2 = 0) (hx : 0 < x) {H : Row}
    (he : u.trialRow (Layout.flip coord) 1 x z x = x • H) :
    (u.proposal F.op (normal D x)).trial F D z x =
      x • Price.linear (features (normal D x) F.op) H := by
  have ha := u.trial_row (D := F) (F := D) (Layout.base (normal D x) F.op).flip
    (one_smul ℝ _) (normal_eq D hx) hs z x
  rw [he,lin_scale] at ha
  exact ha.symm

theorem forward_column (t : Plan) (hs : t.W₁ 2 2 = 0) (hx : 0 < x) {G : Row}
    (he : t.trialRow coord x 1 x z = t.h • coord 1 + x^2 • G) :
    (t.proposal (normal D x) F.op).trial D F x z =
      (t.proposal (normal D x) F.op).h • F.op +
      x^2 • Price.linear (features (normal D x) F.op) G := by
  have h := Layout.base (normal D x) F.op
  have ha := t.trial_row (D := D) (F := F) h (normal_eq D hx) (one_smul ℝ _) hs x z
  rw [he,lin_plus,lin_scale,lin_scale,h.second] at ha
  exact ha.symm

theorem scaled_initial (C : Mat B) (t u : Plan) (hx : 0 < x) {A : Coeff}
    (he : t.initialForm coord x 1 z + u.initialForm (Layout.flip coord) 1 x x =
      t.h • squareForm (coord 1) + x^2 • A) :
    (t.proposal (normal D x) F.op).initial C D F z +
    (u.proposal F.op (normal D x)).initial C F D x =
      (t.proposal (normal D x) F.op).h*square C F.op +
        x^2*Price.arithmetic C (features (normal D x) F.op) A := by
  have h := Layout.base (normal D x) F.op
  have ht := t.initial_form (D := D) (F := F) h (normal_eq D hx) (one_smul ℝ _) C z
  have hu := u.initial_form (D := F) (F := D) h.flip (one_smul ℝ _) (normal_eq D hx) C x
  rw [← ht,← hu,← pair_plus,he,pair_plus,pair_scale,pair_scale,
    pair_square _ _ (Price.second_form C),h.second,Price.second_diag]
  rfl

theorem tail_initial (C : Mat B) (u : Plan) (w : ℝ) (hx : 0 < x) {A : Coeff}
    (he : u.initialForm (Layout.flip coord) 1 x x -
      (w*(107/500)*x^2) • squareForm (coord 0) = x^2 • A) :
    (u.proposal F.op (normal D x)).initial C F D x - w*(107/500)*square C D.op =
    x^2*Price.arithmetic C (features (normal D x) F.op) A := by
  have h := Layout.base (normal D x) F.op
  have hu := u.initial_form (D := F) (F := D) h.flip (one_smul ℝ _) (normal_eq D hx) C x
  have he' := congrArg (Price.pairSum (Price.second C) (features (normal D x) F.op)) he
  rw [pair_minus,hu,pair_scale,pair_square _ _ (Price.second_form C),h.first,Price.second_diag,
    mul_assoc (w*(107/500)),normal_square C D hx,pair_scale] at he'
  exact he'

end CQC.Cover.Boxes
