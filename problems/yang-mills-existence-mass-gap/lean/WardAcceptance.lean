import WardStrip
import WardSpectrum

/-! Independent type checks for the analytic and spectral endpoints.
No field axioms enter the imported Lean modules. The last theorem
shows why the upper endpoint of the excluded interval must be open. -/
noncomputable section
open MeasureTheory Set Complex

namespace WardAcceptance

theorem analytic (r D θ μ C : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
    (hθ : 0 < θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (F : ℂ → ℂ)
    (hol : DiffContOnCl ℂ F {z : ℂ | |z.im| < r ∨ D < |z.re|})
    (bound : ∀ z ∈ closure {z : ℂ | |z.im| < r ∨ D < |z.re|},
      ‖F z‖ ≤ C * Real.exp (-μ * |z.re|)) :
    ‖F 0‖ ≤ C * Real.exp (μ * (max 1 (D / Real.sqrt (1 - θ ^ 2)) - θ * r)) :=
  WardStrip.estimate r D θ μ C hr hD hθ hθ' hμ hC F hol bound

theorem spectral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a : ℝ) (ha : 0 < a) (words : Set X)
    (total : Dense (Submodule.span ℂ words : Set X))
    (measure : X → Measure ℝ) [∀ x, IsFiniteMeasure (measure x)]
    (projection : X →L[ℂ] X)
    (pvm : ∀ x ∈ words, ‖projection x‖ ^ 2 = (measure x).real (Ioo 0 (a / 2)))
    (ward : ∀ x ∈ words, ∀ d : ℝ, 0 < d → d < a / 2 → ∃ C R : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, R ≤ t →
        (∫ E in Ioi (0:ℝ), E * Real.exp (-E * t) ∂(measure x)) ≤
          C * (1+t)^3 * Real.exp (-d*t)) : projection = 0 :=
  WardSpectrum.full words total a ha projection measure pvm ward

theorem endpoint :
    WardSpectrum.Decay (Measure.dirac (1 : ℝ)) 2 ∧
    Measure.dirac (1 : ℝ) (Ioc 0 (2 / 2)) ≠ 0 := by
  constructor
  · intro d _ hd
    refine ⟨1, 0, zero_le_one, ?_⟩
    intro t ht
    have hle : Real.exp (-t) ≤ Real.exp (-d*t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpow : (1 : ℝ) ≤ (1+t)^3 := one_le_pow₀ (by linarith)
    simpa [WardSpectrum.flux, setIntegral_dirac, Set.indicator] using
      hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le hpow)
  · norm_num [Measure.dirac_apply, measurableSet_Ioc, Set.indicator]

#print axioms analytic
#print axioms spectral
#print axioms endpoint

end WardAcceptance
