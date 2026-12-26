import CQC.TestInertia
import CQC.TestWeights
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrals of threshold counts. Every summand is the indicator
of a bounded interval on the positive half-line. The signed test
combines the positive and negative parts of a real spectrum. -/
noncomputable section
namespace CQC.Testing
open Set Filter Topology MeasureTheory Finset

def mark (t a s : ℝ) := if 0 < a + -(t*s) then (1:ℝ) else 0

theorem mark_integral {t : ℝ} (ht : 0 < t) (a : ℝ) :
    IntegrableOn (mark t a) (Ioi 0) ∧
    (∫ s in Ioi 0, mark t a s) = max a 0 / t := by
  have e : mark t a = (Iio (a/t)).indicator (fun _ => (1:ℝ)) := by
    funext s
    simp only [mark,indicator,Set.mem_Iio,lt_div_iff₀ ht,mul_comm s t,← sub_eq_add_neg,sub_pos]
  rw [e]
  constructor
  · rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,integrableOn_const]
    right
    rw [Measure.restrict_apply measurableSet_Iio,Iio_inter_Ioi,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,Real.volume_real_Ioo,
    sub_zero,smul_eq_mul,mul_one]
  rcases le_total a 0 with h|h
  · rw [max_eq_right h,max_eq_right (div_nonpos_of_nonpos_of_nonneg h ht.le),zero_div]
  rw [max_eq_left h,max_eq_left (div_nonneg h ht.le)]

variable {ι : Type*} [Fintype ι]

def tracePlus (e : ι → ℝ) := ∑ i, max (e i) 0

theorem count_integral {t : ℝ} (ht : 0 < t) (e : ι → ℝ) :
    IntegrableOn (fun s => count (fun i => e i + -(t*s))) (Ioi 0) ∧
    (∫ s in Ioi 0, count (fun i => e i + -(t*s))) = tracePlus e / t := by
  have h (i : ι) (_ : i ∈ Finset.univ) : Integrable (mark t (e i)) (volume.restrict (Ioi 0)) :=
    (mark_integral ht _).1
  constructor
  · exact integrable_finset_sum Finset.univ h
  change (∫ s in Ioi 0, ∑ i, mark t (e i) s) = _
  rw [integral_finset_sum Finset.univ h,tracePlus,sum_div]
  exact sum_congr rfl fun i _ => (mark_integral ht _).2

theorem pair_test {t a : ℝ} (ht : 0 < t) :
    (if 0 < a + -t then (1:ℝ) else 0) + (if 0 < -a + -t then (1:ℝ) else 0) =
      if t < |a| then (1:ℝ) else 0 := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h,if_neg (by linarith : ¬0 < -a + -t),add_zero]
    simp only [← sub_eq_add_neg,sub_pos]
  rw [abs_of_nonpos h,if_neg (by linarith : ¬0 < a + -t),zero_add]
  simp only [← sub_eq_add_neg,sub_pos]

theorem paired_counts {t : ℝ} (ht : 0 < t) (d : ι → ℝ) :
    count (fun i => d i + -t) + count (fun i => -d i + -t) =
    ∑ i, if t < |d i| then (1:ℝ) else 0 := by
  rw [count,count,← sum_add_distrib]
  exact sum_congr rfl fun i _ => pair_test ht

theorem sampled (n : ℕ) (d : ι → ℝ) :
    (∑ i, stairs n |d i|) = ∑ k ∈ range n, weight n k *
      (count (fun i => d i + -mesh n (k+1)) + count (fun i => -d i + -mesh n (k+1))) := by
  unfold stairs
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [paired_counts (mesh_pos _ _) d,mul_sum]
  simp only [mul_ite,mul_one,mul_zero]

end CQC.Testing
