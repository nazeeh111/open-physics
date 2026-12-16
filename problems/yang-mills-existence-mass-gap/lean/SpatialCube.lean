import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Sharp cube estimate in the comparison of spatially continuous vectors.
The vanishing mixed integral is a hypothesis. In the application this
comes from the residual Fourier coefficients on the three-torus.
-/

noncomputable section
namespace SpatialCube

open MeasureTheory Set

variable {X : Type*}

/-- Indicator of one coordinate condition. -/
def hit (S : Set X) : X → ℝ := S.indicator (fun _ => 1)

/-- The mixed centered product controls the centered intersection. -/
theorem pointwise (A B C : Set X) (x : X) (f : ℝ)
    (hf : 0 ≤ f) (hh : f ≤ 1 / 2) :
    (1 - f)^2 * (hit (A ∩ B ∩ C) x - f) ≤
    (hit A x - f) * (hit B x - f) * (hit C x - f) := by
  classical
  have h1 := mul_nonneg hf (show 0 ≤ 1 - f by linarith)
  have h2 := mul_nonneg hf (show 0 ≤ 1 - 2 * f by linarith)
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;>
    simp only [hit, Set.indicator, Set.mem_inter_iff, ha, hb, hc,
       and_self, and_true, true_and, and_false, false_and, if_true, if_false] <;>
    linarith only [h1, h2]

private theorem hit_bound (S : Set X) (x : X) (f : ℝ)
    (hf : 0 ≤ f) (hh : f ≤ 1 / 2) : |hit S x - f| ≤ 1 := by
  by_cases h : x ∈ S
  · rw [hit, Set.indicator_of_mem h, abs_le]
    constructor <;> linarith
  · simp only [hit, Set.indicator, h, if_false, abs_le]
    constructor <;> linarith

/-- The bound applies to any finite spectral residual on a Borel energy set,
including measures with atoms at the endpoints of the coordinate intervals. -/
theorem cube [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A B C : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (f : ℝ) (hf : 0 ≤ f) (hh : f ≤ 1 / 2)
    (hz : (∫ x, (hit A x - f) * (hit B x - f) * (hit C x - f) ∂μ) = 0) :
    μ.real (A ∩ B ∩ C) ≤ f * μ.real univ := by
  have hi : MeasurableSet (A ∩ B ∩ C) := (ha.inter hb).inter hc
  have hu : Integrable (hit (A ∩ B ∩ C)) μ :=
    (integrable_const (1 : ℝ)).indicator hi
  have hv : Integrable (fun x => hit (A ∩ B ∩ C) x - f) μ :=
    hu.sub (integrable_const f)
  have hm (S : Set X) (hs : MeasurableSet S) :
      Measurable (fun x => hit S x - f) :=
    (measurable_const.indicator hs).sub measurable_const
  have hw : Integrable (fun x =>
      (hit A x - f) * (hit B x - f) * (hit C x - f)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (((hm A ha).mul (hm B hb)).mul (hm C hc)).aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro x
    simp only [Real.norm_eq_abs, abs_mul]
    have h2 := mul_le_mul (hit_bound A x f hf hh) (hit_bound B x f hf hh)
      (abs_nonneg _) zero_le_one
    simpa only [one_mul] using
      mul_le_mul h2 (hit_bound C x f hf hh) (abs_nonneg _) (by norm_num)
  have he := integral_mono (hv.const_mul ((1 - f)^2)) hw
    (fun x => pointwise A B C x f hf hh)
  rw [integral_const_mul, integral_sub hu (integrable_const f),
    integral_const, smul_eq_mul, hz] at he
  have ht : (∫ x, hit (A ∩ B ∩ C) x ∂μ) = μ.real (A ∩ B ∩ C) := by
    rw [hit, integral_indicator_const (1 : ℝ) hi, smul_eq_mul, mul_one]
  rw [ht] at he
  have hp : 0 < (1 - f)^2 := pow_pos (by linarith) 2
  by_contra h
  have hd : 0 < μ.real (A ∩ B ∩ C) - f * μ.real univ := sub_pos.mpr (lt_of_not_ge h)
  have ht' := mul_pos hp hd
  linarith only [he, ht']

#print axioms pointwise
#print axioms cube

end SpatialCube

