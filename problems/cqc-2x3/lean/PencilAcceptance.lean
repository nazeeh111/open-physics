import CQC.CoverSymmetric

/-! The two orders of integration, with finiteness in the spectral order
as a hypothesis. No hypothesis on the simplicity of any spectrum occurs. -/

noncomputable section
open Matrix Set MeasureTheory CQC.Cover.Physical CQC.Cover.Pencil
open scoped Matrix ComplexOrder

namespace CQC.PencilAudit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

theorem quadratic (p : Pair C L) (i : IntegrableOn (p.rows squareValue) (Ioi 0)) :
    IntegrableOn (test C L) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, test C L t) = ∫ s in Ioi (0:ℝ),
       (∑ j, (twist_herm p.center p.herm s).eigenvalues j ^ 2) / 2 := by
  simpa only [one_mul, p.square_rows] using p.exchange square_weight i

theorem logarithmic (p : Pair C L) (i : IntegrableOn (p.rows entropyValue) (Ioi 0)) :
    IntegrableOn (fun t => test C L t / (1-t^2)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, test C L t / (1-t^2)) = ∫ s in Ioi (0:ℝ),
       -(∑ j, Real.log (1-(twist_herm p.center p.herm s).eigenvalues j ^ 2)) / 2 := by
  simpa only [entropyWeight,div_mul_eq_mul_div,one_mul,p.log_rows] using
    p.exchange entropy_weight i

end CQC.PencilAudit

#print axioms CQC.Cover.Pencil.compare
#print axioms CQC.Cover.Pencil.congruent
#print axioms CQC.Cover.Pencil.normalize
#print axioms CQC.Cover.Pencil.row_count
#print axioms CQC.Cover.Pencil.measurable_layer
#print axioms CQC.Cover.Pencil.layer_area
#print axioms CQC.Cover.Pencil.row_area
#print axioms CQC.Cover.Pencil.Pair.exchange
#print axioms CQC.Cover.Pencil.Pair.rows_nonneg
#print axioms CQC.PencilAudit.quadratic
#print axioms CQC.PencilAudit.logarithmic
