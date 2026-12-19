import CQC.HiddenGrid
import CQC.HiddenGain

/-! A uniformly valid quadratic limit for an entropy increment.
No differentiability of sqrt at zero is required. -/

open MeasureTheory Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

theorem sandwich_increment {s w : ℝ} (hs : 0 ≤ s) (h : s+w^2 < 1) :
    w^2*f s ≤ increment s w ∧ increment s w ≤ w^2*f (s+w^2) := by
  have ha := integrable_layer hs h
  have hg : ∀ t : UnitParam, w^2*f s ≤ Hidden.layer s (w^2) t := by
    intro t
    have hj := segment hs (sq_nonneg w) h t.property
    exact mul_le_mul_of_nonneg_left (f_mono hs (le_add_of_nonneg_right
      (mul_nonneg t.property.1 (sq_nonneg _))) hj.2) (sq_nonneg _)
  have hu : ∀ t : UnitParam, Hidden.layer s (w^2) t ≤ w^2*f (s+w^2) := by
    intro t
    have hj := segment hs (sq_nonneg w) h t.property
    exact mul_le_mul_of_nonneg_left (f_mono hj.1
      (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) t.property.2)) h) (sq_nonneg _)
  have h₁ := integral_mono (integrable_const (w^2*f s)) ha hg
  have h₂ := integral_mono ha (integrable_const (w^2*f (s+w^2))) hu
  rw [integral_layer hs (sq_nonneg w) h] at h₁ h₂
  simpa [increment] using And.intro h₁ h₂

theorem eventually_small {s : ℝ} (h : s < 1) (w : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), s+(t*w)^2 < 1 := by
  have hc : ContinuousAt (fun t : ℝ => s+(t*w)^2) 0 := by fun_prop
  have he : s+((0:ℝ)*w)^2 < 1 := by simpa using h
  exact (hc.continuousWithinAt (s := Set.Ioi 0)).eventually (Iio_mem_nhds he)

theorem limit_increment {s : ℝ} (hs : 0 ≤ s) (h : s < 1) (w : ℝ) :
    Tendsto (fun t : ℝ => increment s (t*w)/t^2) (𝓝[>] 0) (𝓝 (w^2*f s)) := by
  have hc : ContinuousAt (fun t : ℝ => f (s+(t*w)^2)) 0 := by
    have hh : ContinuousAt f (s+(0*w)^2) := by simpa using cont_f hs h
    exact hh.comp (f := fun t : ℝ => s+(t*w)^2) (by fun_prop)
  have ht : Tendsto (fun t : ℝ => w^2*f (s+(t*w)^2)) (𝓝[>] 0) (𝓝 (w^2*f s)) := by
    have hh : ContinuousAt (fun t : ℝ => w^2*f (s+(t*w)^2)) 0 := continuousAt_const.mul hc
    simpa using (hh.continuousWithinAt (s := Set.Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_small h w,eventually_mem_nhdsWithin] with t ht hp
    have hh := (sandwich_increment hs ht).1
    change 0 < t at hp
    rw [le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [hh]
  · filter_upwards [eventually_small h w,eventually_mem_nhdsWithin] with t ht hp
    have hh := (sandwich_increment hs ht).2
    change 0 < t at hp
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [hh]

def axisGain (c u w : ℝ) := increment (u^2) w-c*increment 0 w
def axisCost (c u w : ℝ) := increment (u^2) w-c*w^2

def QuadraticLimit (T : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ u w : ℝ, u^2 < 1 →
  Tendsto (fun t : ℝ => T u (t*w)/t^2) (𝓝[>] 0) (𝓝 (w^2*(f (u^2)-c)))

theorem gain_limit (c : ℝ) : QuadraticLimit (axisGain c) c := by
  intro u w hu
  have ht := (limit_increment (sq_nonneg u) hu w).sub
    ((limit_increment (show (0:ℝ) ≤ 0 from le_rfl) zero_lt_one w).const_mul c)
  have hf : f 0 = 1 := by norm_num [f,H]
  rw [hf,mul_one,mul_comm c (w^2),← mul_sub] at ht
  simpa only [axisGain,sub_div,mul_div_assoc] using ht

theorem cost_limit (c : ℝ) : QuadraticLimit (axisCost c) c := by
  intro u w hu
  have ht := (limit_increment (sq_nonneg u) hu w).sub
    (tendsto_const_nhds (x := w^2*c))
  rw [← mul_sub] at ht
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t h
  change 0 < t at h
  unfold axisCost
  field_simp
  ring

end CQC.Hidden
