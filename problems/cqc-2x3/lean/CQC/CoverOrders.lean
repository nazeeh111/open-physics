import CQC.CoverDensity

/-! The symmetric sum over both signs of a binary contrast. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Filter Set Topology MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

variable {w V : ℝ → ℝ}

/-- The hypotheses concern two positive definite, equally weighted blocks.
Their traces need not agree. -/
structure Pair (C L : Mat ι) : Prop where
  center : C.PosDef
  herm : L.IsHermitian
  minus : (C-L).PosDef
  plus : (C+L).PosDef

omit [DecidableEq ι] in
theorem Pair.reverse (p : Pair C L) : Pair C (-L) :=
  ⟨p.center,p.herm.neg,by simpa using p.plus,by simpa [sub_eq_add_neg] using p.minus⟩

def Pair.rows (p : Pair C L) (V : ℝ → ℝ) (s : ℝ) :=
  row p.center p.herm V s + row p.center p.herm.neg V s

def two (C L : Mat ι) (w : ℝ → ℝ) (s t : ℝ) := kernel C L w s t + kernel C (-L) w s t

def test (C L : Mat ι) (t : ℝ) := excess (L-t • C) + excess (-L-t • C)

theorem Pair.row_values (p : Pair C L) (h : Weight w V) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (two C L w s) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, two C L w s t) = p.rows V s := by
  obtain ⟨i,e⟩ := row_area p.center p.herm p.minus h hs
  obtain ⟨j,f⟩ := row_area p.center p.herm.neg p.reverse.minus h hs
  exact ⟨i.add j,(integral_add i j).trans (congrArg₂ (· + ·) e f)⟩

theorem Pair.column_values (p : Pair C L) (w : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0:ℝ), two C L w s t) = w t * test C L t := by
  obtain ⟨i,e⟩ := layer_area p.center p.herm ht
  obtain ⟨j,f⟩ := layer_area p.center p.herm.neg ht
  unfold two kernel
  simp_rw [mul_assoc (w t),← mul_add (w t)]
  rw [integral_const_mul,integral_add i j,e,f,test]

theorem Pair.joint_measurable (p : Pair C L) (h : Weight w V) :
    Measurable (Function.uncurry (two C L w)) := by
  have g : Measurable (fun x : ℝ × ℝ => w x.2 * x.2) :=
    (h.measurable.comp measurable_snd).mul measurable_snd
  exact (g.mul (measurable_layer p.center p.herm)).add
    (g.mul (measurable_layer p.center p.herm.neg))

theorem two_nonneg (C L : Mat ι) (h : Weight w V) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ two C L w s t := by
  have k (M : Mat ι) : 0 ≤ kernel C M w s t :=
    mul_nonneg (mul_nonneg (h.nonneg t ht) ht.1.le) (count_nonneg _)
  exact add_nonneg (k L) (k (-L))

end CQC.Cover.Pencil
