import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Consequences of cubic regular variation for a cumulative ultraviolet
spectral mass. All limits here are at positive infinity on the real line. -/
namespace UVTail
open Filter Topology

/-- A cubic leading factor with a slowly varying correction gives the
multiplicative window ratio. A constant prefactor can be included in L. -/
theorem cubic_ratio (F L : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hL : ∀ᶠ x in atTop, 0 < L x)
    (heq : Tendsto (fun x => F x / (x ^ 3 * L x)) atTop (𝓝 1))
    (hslow : Tendsto (fun x => L (c * x) / L x) atTop (𝓝 1)) :
    Tendsto (fun x => F (c * x) / F x) atTop (𝓝 (c ^ 3)) := by
  have dilate : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have hd := heq.comp dilate
  have hr := hd.div heq (by norm_num : (1 : ℝ) ≠ 0)
  have hconst : Tendsto (fun _ : ℝ => c ^ 3) atTop (𝓝 (c ^ 3)) := tendsto_const_nhds
  have h := (hconst.mul hslow).mul hr
  simp only [Function.comp_apply, div_one, mul_one] at h
  apply h.congr'
  have hpos : ∀ᶠ x in atTop, 0 < F x / (x ^ 3 * L x) := heq.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL, dilate.eventually hL, hpos] with x hx hl hcl hf
  change c ^ 3 * (L (c * x) / L x) *
    ((F (c * x) / ((c * x) ^ 3 * L (c * x))) / (F x / (x ^ 3 * L x))) = _
  have hfx : F x ≠ 0 := by
    intro hz
    simp [hz] at hf
  change 0 < L (c * x) at hcl
  field_simp [ne_of_gt hx, ne_of_gt hc, ne_of_gt hl, ne_of_gt hcl, hfx]
  ring

/-- Positive cumulative mass eventually grows strictly in every fixed
multiplicative window with ratio c>1. The limit is the fraction of all
mass below c*x that lies in the window (x,c*x]. -/
theorem window_fraction (F : ℝ → ℝ) (c : ℝ) (hc : 1 < c)
    (hpos : ∀ᶠ x in atTop, 0 < F x)
    (ratio : Tendsto (fun x => F (c * x) / F x) atTop (𝓝 (c ^ 3))) :
    (∀ᶠ x in atTop, F x < F (c * x)) ∧
      Tendsto (fun x => (F (c * x) - F x) / F (c * x)) atTop (𝓝 (1 - 1 / c ^ 3)) := by
  have hp : 1 < c ^ 3 := one_lt_pow₀ hc (by decide)
  have hlarge : ∀ᶠ x in atTop, 1 < F (c * x) / F x := ratio.eventually (Ioi_mem_nhds hp)
  have hgrow : ∀ᶠ x in atTop, F x < F (c * x) := by
    filter_upwards [hlarge, hpos] with x h hx
    simpa only [one_mul] using (lt_div_iff₀ hx).mp h
  refine ⟨hgrow, ?_⟩
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hconst.sub (hconst.div ratio (ne_of_gt (zero_lt_one.trans hp)))
  apply h.congr'
  filter_upwards [hpos, hgrow] with x hx hy
  change 1 - 1 / (F (c * x) / F x) = _
  field_simp [ne_of_gt hx, ne_of_gt (hx.trans hy)]

open MeasureTheory Set

/-- For a locally finite Borel measure, the cumulative increment is the
mass of the half-open spectral window. This version starts from a cubic
asymptotic equivalent and a slowly varying correction. -/
theorem spectral_window (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (L : ℝ → ℝ) (c : ℝ) (hc : 1 < c)
    (hL : ∀ᶠ x in atTop, 0 < L x)
    (heq : Tendsto (fun x => μ.real (Icc 0 x) / (x ^ 3 * L x)) atTop (𝓝 1))
    (hslow : Tendsto (fun x => L (c * x) / L x) atTop (𝓝 1)) :
    (∀ᶠ x in atTop, 0 < μ.real (Ioc x (c * x))) ∧
      Tendsto (fun x => μ.real (Ioc x (c * x)) / μ.real (Icc 0 (c * x)))
        atTop (𝓝 (1 - 1 / c ^ 3)) := by
  let F (x : ℝ) := μ.real (Icc 0 x)
  have hr := cubic_ratio F L c (zero_lt_one.trans hc) hL heq hslow
  have hp : ∀ᶠ x in atTop, 0 < F x := by
    have positive : ∀ᶠ x in atTop, 0 < F x / (x ^ 3 * L x) := heq.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [positive, hL, eventually_gt_atTop (0 : ℝ)] with x h hl hx
    exact (div_pos_iff_of_pos_right (mul_pos (pow_pos hx 3) hl)).mp h
  obtain ⟨growth, limit⟩ := window_fraction F c hc hp hr
  have split (x : ℝ) (hx : 0 ≤ x) : F (c * x) - F x = μ.real (Ioc x (c * x)) := by
    have hcx : x ≤ c * x := by simpa using mul_le_mul_of_nonneg_right hc.le hx
    have hdis : Disjoint (Icc 0 x) (Ioc x (c * x)) :=
      disjoint_left.mpr (fun a ha hb => (not_lt_of_ge ha.2) hb.1)
    have h := measureReal_union (μ := μ) hdis measurableSet_Ioc
      measure_Icc_lt_top.ne measure_Ioc_lt_top.ne
    rw [Icc_union_Ioc_eq_Icc hx hcx] at h
    dsimp [F]
    linarith
  constructor
  · filter_upwards [growth, eventually_gt_atTop (0 : ℝ)] with x h hx
    rw [← split x hx.le]
    exact sub_pos.mpr h
  · apply limit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [split x hx.le]

#print axioms cubic_ratio
#print axioms window_fraction
#print axioms spectral_window
end UVTail
