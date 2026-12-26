import CQC.CoverMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! One integration order recovers the trace of the positive part. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Filter Set Topology MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

open Classical in
/-- The trace of the positive part of a Hermitian matrix. -/
def excess (M : Mat ι) : ℝ :=
  if h : M.IsHermitian then ∑ i, max (h.eigenvalues i) 0 else 0

theorem excess_eq (hm : L.IsHermitian) {l : ι → ℝ} {U : Frame ι}
    (e : Resolves L U l) : excess L = ∑ i, max (l i) 0 := by
  rw [excess,dif_pos hm]
  exact spectral_sum (canonical hm) e (fun t => max t 0)

def tailStep (a t s : ℝ) : ℝ := if t*s < a then t else 0

theorem step_area (a : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (tailStep a t) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), tailStep a t s) = max a 0 := by
  have f : tailStep a t = (Iio (a/t)).indicator (fun _ => t) := by
    ext s
    simp only [tailStep,indicator,mem_Iio,lt_div_iff₀ ht,mul_comm t s]
  rw [f,IntegrableOn,integrable_indicator_iff measurableSet_Iio,
    IntegrableOn,Measure.restrict_restrict measurableSet_Iio,integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
  refine ⟨integrableOn_const.mpr (.inr (by simp [Real.volume_Ioo])),?_⟩
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,smul_eq_mul,
    max_mul_of_nonneg _ _ ht.le,div_mul_cancel₀ _ ht.ne',zero_mul]

theorem layer_area (hc : C.PosDef) (hl : L.IsHermitian) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => t * quadrant C L s t) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), t * quadrant C L s t) = excess (L - t • C) := by
  let l := (herm_shift hl hc.1 t).eigenvalues
  have e : (fun s => t * quadrant C L s t) =ᵐ[volume.restrict (Ioi 0)]
      fun s => ∑ i, tailStep (l i) t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    simp only [quadrant_eq C L hs.le ht.le,column_count hc hl,Finset.mul_sum,l,tailStep,
      mul_ite,mul_one,mul_zero]
  have hint (i : ι) (_ : i ∈ Finset.univ) := (step_area (l i) ht).1
  rw [IntegrableOn,integrable_congr e,integral_congr_ae e,integral_finset_sum _ hint,
    excess,dif_pos (herm_shift hl hc.1 t)]
  exact ⟨integrable_finset_sum _ hint,Finset.sum_congr rfl (fun i _ => (step_area (l i) ht).2)⟩

end CQC.Cover.Pencil
