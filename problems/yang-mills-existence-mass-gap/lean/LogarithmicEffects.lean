
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Parts of the local entropy and spectral weight arguments. The local net,
the logarithm functional calculus, relative entropy formula, translation
law and spin-two representation are analytic inputs, not axioms here.
-/
noncomputable section
namespace LogarithmicEffects
open MeasureTheory Set

/-- Scalar second-derivative estimate for the expectation of a positive generator. -/
theorem positive_generator {E B g : ℝ} (hB : 0 < B)
    (h : ∀ t : ℝ, 0 ≤ E + t*g + t^2*B/2) : g^2 ≤ 2*E*B := by
  have q := h (-g/B)
  have hq := mul_nonneg (show 0 ≤ 2*B by positivity) q
  have key : 2*B*(E + -g/B*g + (-g/B)^2*B/2) = 2*E*B-g^2 := by
    field_simp
    ring
  rw [key] at hq
  exact sub_nonneg.mp hq

/-- Removal of an additive constant by tensor powers, with no assumption on the
size of a one-copy relative entropy except finiteness. -/
theorem copies {S C R E : ℝ} (h : ∀ n : ℕ, (n : ℝ)*S ≤ C*(1+R*((n : ℝ)*E))) :
    S ≤ C*R*E := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(S-C*R*E))
  have hu := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  linarith only [hu,h n]

/-- Once the rare effect estimate is known, the high-energy part of the
smeared input cannot mask a large low-energy component. -/
theorem heat_contradiction {a lo hi q : ℝ} (ha : 0 < a)
    (hl : 8*a < lo) (hh : hi ≤ a) (hq : 0 ≤ q)
    (htri : q ≤ a + hi) (hsmall : lo^2 ≤ 2*q^2) : False := by
  nlinarith [sq_nonneg (lo-8*a),mul_le_mul_of_nonneg_left htri hq,
    mul_le_mul_of_nonneg_right (show q ≤ 2*a by linarith) ha.le]

/-- Absorb the cost of the modulated resolvent test. -/
theorem absorb {N n γ C x : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ C)
    (hg : C*γ ≤ 1/4) (h : N ≤ 2+n+γ*x) :
    C*N-x/2 ≤ C*(2+n)-x/4 := by
  linarith only [mul_le_mul_of_nonneg_left h hc,mul_le_mul_of_nonneg_right hg hx]

/-- Local cutoff to continuous band, including a singular positive mass measure.
Here u is the cutoff on squared mass. -/
theorem mass_integral (μ : Measure ℝ) (u : ℝ)
    (hm : μ (Ioc 0 u) ≠ ⊤) :
    (∫ σ in Ioc 0 u, σ ∂μ) ≤ u * μ.real (Ioc 0 u) := by
  letI : IsFiniteMeasure (μ.restrict (Ioc 0 u)) :=
    ⟨by simpa using lt_top_iff_ne_top.mpr hm⟩
  have hi : IntegrableOn (fun σ : ℝ => σ) (Ioc 0 u) μ := by
    refine (integrable_const (μ := μ.restrict (Ioc 0 u)) u).mono'
      continuous_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioc] with σ hσ
    rw [Real.norm_eq_abs,abs_of_pos hσ.1]
    exact hσ.2
  have hle := setIntegral_mono_on hi
    (integrable_const (μ := μ.restrict (Ioc 0 u)) u) measurableSet_Ioc
    (fun _ h => h.2)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hle
  exact hle

/-- Convert a lower bound on the first moment into a lower bound on an
integral against any measurable majorant on the cut. -/
theorem thin_band (μ : Measure ℝ) (u p t c J : ℝ) (hu : 0 < u)
    (hm : μ (Ioc 0 u) ≠ ⊤)
    (f : ℝ → ℝ) (hi : IntegrableOn f (Ioc 0 u) μ)
    (hc : 0 ≤ c) (hlo : J ≤ ∫ σ in Ioc 0 u, σ ∂μ)
    (hw : ∀ σ ∈ Ioc 0 u, c*p^4 ≤ f σ * t) (ht : 0 < t) :
    c*p^4*J ≤ u * ((∫ σ in Ioc 0 u, f σ ∂μ) * t) := by
  letI : IsFiniteMeasure (μ.restrict (Ioc 0 u)) :=
    ⟨by simpa using lt_top_iff_ne_top.mpr hm⟩
  have hconst : ∀ σ ∈ Ioc 0 u, c*p^4/t ≤ f σ := fun σ h => (div_le_iff₀ ht).mpr (hw σ h)
  have ha := setIntegral_mono_on
    (integrable_const (μ := μ.restrict (Ioc 0 u)) (c*p^4/t)) hi measurableSet_Ioc hconst
  rw [setIntegral_const,smul_eq_mul,← mul_div_assoc] at ha
  have hb := (div_le_iff₀ ht).mp ha
  calc
    _ ≤ c*p^4*(u*μ.real (Ioc 0 u)) :=
      mul_le_mul_of_nonneg_left (hlo.trans (mass_integral μ u hm)) (by positivity)
    _ = u * (μ.real (Ioc 0 u) * (c*p^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hu.le

/-- Every timelike shell in (0,p/t] contributes a fixed fraction of its
near-cone weight. Neither the momentum nor the time is a lattice index. -/
theorem shell_window {t p E σ : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hE : 0 ≤ E) (hs : 0 ≤ σ) (hone : 1 ≤ t*p) (hc : σ ≤ p/t)
    (he : E^2 = p^2 + σ) :
    p ≤ E ∧ E ≤ 2*p ∧ Real.exp (-(1:ℝ)/2) ≤ Real.exp (t*p)*Real.exp (-t*E) := by
  have hlo : p ≤ E := by nlinarith
  have htσ := (le_div_iff₀ ht).mp hc
  have hpσ : σ ≤ p^2 := (le_div_iff₀ ht).mpr htσ |>.trans
    ((div_le_iff₀ ht).mpr (by nlinarith [mul_le_mul_of_nonneg_left hone hp.le]))
  have hhi : E ≤ 2*p := by nlinarith
  have hs' : 2*p * ((E-p)*t) ≤ p := by
    nlinarith only [htσ, mul_nonneg (sq_nonneg (E-p)) ht.le,
      congrArg (fun x : ℝ => x*t) he]
  refine ⟨hlo,hhi,?_⟩
  rw [← Real.exp_add,Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hs']

#print axioms positive_generator
#print axioms copies
#print axioms heat_contradiction
#print axioms absorb
#print axioms mass_integral
#print axioms thin_band
#print axioms shell_window
end LogarithmicEffects
