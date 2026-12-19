import CQC.Radial
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Lebesgue measure on the parameter square, its moments, and the
logarithmic primitive used in the real scalar estimate. -/

open MeasureTheory
noncomputable section
namespace CQC.MomentLift

abbrev UnitParam := Set.Icc (0:ℝ) 1

def law : Measure UnitParam := Measure.comap Subtype.val (volume : Measure ℝ)

instance law_probability : IsProbabilityMeasure law where
  measure_univ := by
    unfold law
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

theorem unit_power (n : ℕ) :
    ∫ a : UnitParam, a.val^n ∂law = 1/((n:ℝ)+1) := by
  have h : ∫ a : UnitParam, a.val^n ∂law =
      ∫ t in Set.Icc (0:ℝ) 1, t^n :=
    integral_subtype_comap measurableSet_Icc (fun t : ℝ => t^n)
  rw [h,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_pow]
  simp

def powerPair (k m : ℕ) (a : UnitParam × UnitParam) := a.1.val^k * a.2.val^m

theorem square_power (k m : ℕ) :
    (∫ a, powerPair k m a ∂law.prod law) = 1/((k:ℝ)+1)*(1/((m:ℝ)+1)) := by
  have h : (∫ a, powerPair k m a ∂law.prod law) =
      (∫ s : UnitParam, s.val^k ∂law)*(∫ t : UnitParam, t.val^m ∂law) :=
    integral_prod_mul (fun s : UnitParam => s.val^k) (fun t : UnitParam => t.val^m)
  rw [h,unit_power,unit_power]

theorem integrable_powerPair (k m : ℕ) :
    Integrable (powerPair k m) (law.prod law) := by
  have hc : Continuous (powerPair k m) := by unfold powerPair; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def primitive (b a : ℝ) :=
  Real.log (1-a) + Real.log (1-b) - Real.log (1-a-b) - a*b/(1-b)

def rational (a b : ℝ) := a*b*(2-a-b)/((1-a)*(1-b)*(1-a-b))

theorem origin {b : ℝ} : primitive b 0 = 0 := by simp [primitive]

set_option maxHeartbeats 500000 in
theorem derivative {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < 1) :
    HasDerivAt (primitive b) (rational a b) a := by
  have h₁ : 1-a ≠ 0 := by linarith
  have h₂ : 1-b ≠ 0 := by linarith
  have h₃ : 1-a-b ≠ 0 := by linarith
  have p := hasDerivAt_id' a
  have q := p.const_sub 1
  have r := (q.log h₁).add_const (Real.log (1-b))
  have s := r.sub ((q.sub_const b).log h₃)
  convert s.sub ((p.mul_const b).div_const (1-b)) using 1
  unfold rational
  field_simp
  ring

theorem inner_integral {b p : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (h : p+b < 1) :
    (∫ s in (0:ℝ)..1, rational (s*p) b * p) = primitive b p := by
  have h₀ : ∀ s ∈ Set.uIcc (0:ℝ) 1, 0 ≤ s*p ∧ s*p+b < 1 := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact ⟨mul_nonneg hs.1 hp, by linarith only [h,mul_le_of_le_one_left hp hs.2]⟩
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun w => primitive b (w*p)) (rational (s*p) b*p) s := by
    intro s hs
    have hh := derivative (h₀ s hs).1 hb (h₀ s hs).2
    have hq : HasDerivAt (fun w : ℝ => w*p) p s := by
      simpa using (hasDerivAt_id' s).mul_const p
    exact hh.comp s hq
  have hc : ContinuousOn (fun s : ℝ => rational (s*p) b*p) (Set.uIcc 0 1) := by
    apply ContinuousOn.mul _ continuousOn_const
    unfold rational
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := h₀ s hs
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  simp [origin]

end CQC.MomentLift
