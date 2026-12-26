import CQC.CoverOrders

/-! Fubini's theorem for the binary trace test. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Filter Set Topology MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

variable {w V : ℝ → ℝ}

theorem Pair.rows_nonneg (p : Pair C L) (h : Weight w V) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ p.rows V s := by
  rw [← (p.row_values h hs).2]
  exact setIntegral_nonneg measurableSet_Ioo (fun _ ht => two_nonneg _ _ h s ht)

theorem Pair.integrable (p : Pair C L) (h : Weight w V) (hi : IntegrableOn (p.rows V) (Ioi 0)) :
    Integrable (Function.uncurry (two C L w))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
  rw [integrable_prod_iff (p.joint_measurable h).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact (p.row_values h hs.le).1
  apply (show Integrable _ _ from hi).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [← (p.row_values h hs.le).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (Real.norm_of_nonneg (two_nonneg _ _ h s ht)).symm

/-- Equality of the iterated integrals, including integrability of the
trace expression over the open interval. The caller supplies finiteness
in the spectral order only. -/
theorem Pair.exchange (p : Pair C L) (h : Weight w V) (hi : IntegrableOn (p.rows V) (Ioi 0)) :
    IntegrableOn (fun t => w t * test C L t) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, w t * test C L t) = ∫ s in Ioi (0:ℝ), p.rows V s := by
  have hi' := p.integrable h hi
  have e : (fun t => ∫ s in Ioi (0:ℝ), two C L w s t) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t => w t * test C L t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact p.column_values w ht.1
  refine ⟨hi'.integral_prod_right.congr e,?_⟩
  rw [← integral_congr_ae e,← integral_integral_swap hi']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact (p.row_values h hs.le).2

end CQC.Cover.Pencil
