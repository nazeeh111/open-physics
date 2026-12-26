import CQC.CoverAcross
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The other integration order recovers scalar primitives of the spectral parameters. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Filter Set Topology MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

/-- The two weights below are 1 and 1/(1-t²). We only need continuity
below 1, so a possible endpoint pole never enters an FTC argument. -/
structure Weight (w V : ℝ → ℝ) : Prop where
  measurable : Measurable w
  continuous : ContinuousOn w (Ico 0 1)
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ w t
  zero : V 0 = 0
  deriv : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt V (w t*t) t

variable {w V : ℝ → ℝ}

theorem Weight.local_area (h : Weight w V) {a : ℝ} (ha : a < 1) :
    IntegrableOn (fun t => w t * t) (Ioo 0 a) ∧
    (∫ t in Ioo (0:ℝ) a, w t * t) = V (max a 0) := by
  rcases le_or_gt a 0 with e|e
  · simp [Ioo_eq_empty_of_le e,max_eq_right e,h.zero]
  have i : Icc 0 a ⊆ Ico (0:ℝ) 1 := fun _ ht => ⟨ht.1,ht.2.trans_lt ha⟩
  have c := (h.continuous.mono i).mul (continuousOn_id' _)
  have f : IntervalIntegrable (fun t => w t * t) volume 0 a :=
    (by rw [uIcc_of_le e.le];exact c : ContinuousOn (fun t => w t*t) (uIcc 0 a)).intervalIntegrable
  refine ⟨c.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le e.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V) _ f,h.zero,sub_zero,max_eq_left e.le]
  intro t ht
  rw [uIcc_of_le e.le] at ht
  exact h.deriv t (i ht)

def weightedStep (w : ℝ → ℝ) (a t : ℝ) := w t*t*(if t < a then 1 else 0)

theorem Weight.step (h : Weight w V) {a : ℝ} (ha : a < 1) :
    IntegrableOn (weightedStep w a) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, weightedStep w a t) = V (max a 0) := by
  have eq : weightedStep w a = (Iio a).indicator (fun t => w t*t) := by
    funext t
    simp only [weightedStep,indicator,mem_Iio,mul_ite,mul_one,mul_zero]
  rw [eq,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioo_inter_Iio,min_eq_right ha.le]
  exact h.local_area ha

def row (hc : C.PosDef) (hl : L.IsHermitian) (V : ℝ → ℝ) (s : ℝ) :=
  ∑ i, V (max ((twist_herm hc hl s).eigenvalues i) 0)

def kernel (C L : Mat ι) (w : ℝ → ℝ) (s t : ℝ) := w t*t * quadrant C L s t

theorem row_area (hc : C.PosDef) (hl : L.IsHermitian) (he : (C-L).PosDef)
    (h : Weight w V) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (kernel C L w s) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, kernel C L w s t) = row hc hl V s := by
  let l := (twist_herm hc hl s).eigenvalues
  have e : kernel C L w s =ᵐ[volume.restrict (Ioo 0 1)]
      fun t => ∑ i, weightedStep w (l i) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [kernel,quadrant_eq C L hs ht.1.le,row_count hc hl hs,Finset.mul_sum,l,weightedStep]
  have hint (i : ι) (_ : i ∈ Finset.univ) := (h.step (twist_lt hc hl he hs i)).1
  rw [IntegrableOn,integrable_congr e,integral_congr_ae e,integral_finset_sum _ hint]
  exact ⟨integrable_finset_sum _ hint,
    Finset.sum_congr rfl (fun i _ => (h.step (twist_lt hc hl he hs i)).2)⟩

end CQC.Cover.Pencil
