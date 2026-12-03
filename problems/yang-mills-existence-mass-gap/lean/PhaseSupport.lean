import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! Continuous nonnegative observables on a phase space are detectable from
their averages under a full-support law. -/
namespace PhaseSupport
open MeasureTheory Set

/-- A compact phase space makes every continuous real observable integrable.
Positive mass on every nonempty open set allows evaluation at every phase. -/
theorem integral_zero_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (f : X → ℝ) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) : (∫ x, f x ∂μ) = 0 ↔ ∀ x, f x = 0 := by
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  constructor
  · intro hz
    have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
    exact fun x => congrFun (Measure.eq_of_ae_eq hae hf continuous_zero) x
  · intro allzero
    simp only [allzero, integral_zero]

/-- Quantitative localization. On a measurable positive-mass region where
f falls at most eps below f(x), an upper bound on the average gives a
pointwise upper bound. A metric ball is one possible region. -/
theorem local_mass_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hi : Integrable f μ) (hn : ∀ y, 0 ≤ f y)
    (x : X) (s : Set X) (hs : MeasurableSet s) (b eps C : ℝ) (hb : 0 < b)
    (mass : b ≤ μ.real s) (osc : ∀ y ∈ s, f x - eps ≤ f y)
    (avg : (∫ y, f y ∂μ) ≤ C) : f x ≤ eps + C / b := by
  have hC : 0 ≤ C := (integral_nonneg hn).trans avg
  by_cases low : f x ≤ eps
  · exact low.trans (le_add_of_nonneg_right (div_nonneg hC hb.le))
  have h := setIntegral_ge_of_const_le (μ := μ) hs (measure_ne_top μ s) osc hi.integrableOn
  have h' := setIntegral_le_integral (s := s) hi (Filter.Eventually.of_forall hn)
  have bound : (f x - eps) * b ≤ C :=
    (mul_le_mul_of_nonneg_left mass (by linarith)).trans (h.trans (h'.trans avg))
  linarith [(le_div_iff₀ hb).mpr bound]

/-- For a Lipschitz observable the oscillation term can be computed on a
ball. Every such ball has positive mass under the full-support law. -/
theorem lipschitz_ball_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (hi : Integrable f μ) (hn : ∀ y, 0 ≤ f y) (K : NNReal)
    (hK : LipschitzWith K f) (x : X) (r C : ℝ) (hr : 0 < r)
    (avg : (∫ y, f y ∂μ) ≤ C) :
    f x ≤ (K : ℝ) * r + C / μ.real (Metric.ball x r) := by
  have hmass : 0 < μ.real (Metric.ball x r) :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos μ x hr)) (measure_ne_top μ _)
  apply local_mass_bound μ f hi hn x (Metric.ball x r) Metric.isOpen_ball.measurableSet
    _ _ C hmass le_rfl _ avg
  intro y hy
  have hdist := hK.dist_le_mul_of_le (Metric.mem_ball.mp hy).le
  rw [Real.dist_eq] at hdist
  linarith [(abs_le.mp hdist).1]

#print axioms integral_zero_iff
#print axioms local_mass_bound
#print axioms lipschitz_ball_bound
end PhaseSupport
