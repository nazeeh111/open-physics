import CQC.WeylSquareCheck

/-! Interfaces to the physical small-square theorem, including vanishing
and negative means. The hypotheses of the first two theorems are explicit. -/
noncomputable section
namespace CQC.Cover.Weyl.Square.Audit
open CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Application
open Matrix
open scoped Matrix ComplexOrder

theorem physical (h : ∀ i j, j ≤ i → Suffices i j) :
    ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z :=
  square_input (ten h)

theorem mixed {i j : Fin 4} (h : Suffices i j) {C A D : Mat B} (hc : C.PosSemidef)
    (ht : trace C = 1) (hu : CQC.Testing.expect C A = 0) (hv : CQC.Testing.expect C D = 0)
    {X Y : Frame B} {a b : B → ℝ} (hp : unbiased X Y) (ha : Resolves A X a) (hb : Resolves D Y b) :
    scorePrice C A D 1 1 / 2000 ≤ pairedPrice C A D 1 1
      (vertexL i) (vertexG i) (vertexL j) (vertexG j) :=
  h.unit C A D hc ht hu hv X Y a b hp ha hb

theorem signed_scale (C A D : Mat B) (l g m h : ℝ) :
    pairedPrice C ((-2:ℝ) • A) ((3:ℝ) • D) (-2) 3 l g m h =
      36 * pairedPrice C A D 1 1 l g m h := by
  rw [paired_scale]
  norm_num

example (C A D : Mat B) :
    scorePrice C A D 0 0 = 0 := by simp [scorePrice]

example (C A D : Mat B) (l g m h : ℝ)
    (p : ∀ s t : ℝ, s ≠ 0 → t ≠ 0 →
      scorePrice C A D s t / 2000 ≤ pairedPrice C A D s t l g m h) :
    scorePrice C A D (-1) 0 / 2000 ≤ pairedPrice C A D (-1) 0 l g m h :=
  extend_means C A D l g m h p (-1) 0

example : vertexL 0 = 1 ∧ vertexG 0 = 0 ∧ vertexL 3 = 41/40 ∧ vertexG 3 = 87/10000 := by
  simp only [vertexL,vertexG,show (0 : Fin 4).val = 0 by rfl,
    show (3 : Fin 4).val = 3 by rfl]
  norm_num

end CQC.Cover.Weyl.Square.Audit

#print axioms CQC.Cover.Weyl.Square.paired_scale
#print axioms CQC.Cover.Weyl.Square.extend_means
#print axioms CQC.Cover.Weyl.Square.unit_implies
#print axioms CQC.Cover.Weyl.Square.Expr.expand_two
#print axioms CQC.Cover.Weyl.Square.target_eq
#print axioms CQC.Cover.Weyl.Square.ten
#print axioms CQC.Cover.Weyl.Square.matrix_sign
#print axioms CQC.Cover.Weyl.Square.center_sign
#print axioms CQC.Cover.Weyl.Square.encode
#print axioms CQC.Cover.Weyl.Square.verified
#print axioms CQC.Cover.Weyl.Square.Audit.physical
#print axioms CQC.Cover.Weyl.Square.Audit.mixed
#print axioms CQC.Cover.Weyl.Square.Audit.signed_scale
