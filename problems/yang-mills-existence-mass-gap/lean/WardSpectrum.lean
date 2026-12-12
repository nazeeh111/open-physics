import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
From differentiable reflected correlations to a full spectral exclusion.

All real times below are physical times. Positivity and exponential estimates
are for the spectral integral of the negative derivative. No uniformity of
the prefactor or the starting time in the generating vector is required.
-/
noncomputable section
namespace WardSpectrum
open MeasureTheory Set

/-- A polynomial prefactor cannot hide a strictly smaller exponential rate. -/
theorem rates (A C b d R : ℝ) (ha : 0 < A) (hb : b < d) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, R ≤ t → A * Real.exp (-b * t) ≤ C * (1 + t)^3 * Real.exp (-d * t)) :
    False := by
  have hd : 0 < d - b := sub_pos.mpr hb
  have hp : 0 < A * (d - b)^4 := by positivity
  let t := max R (max 1 (192 * C / (A * (d - b)^4) + 1))
  have ht : R ≤ t := le_max_left _ _
  have h1 : 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 192 * C / (A * (d - b)^4) < t := by
    exact (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : 192 * C < t * (A * (d - b)^4) := (div_lt_iff₀ hp).mp h2
  have ht0 : 0 < t := by linarith
  have hex : A * Real.exp ((d - b) * t) ≤ C * (1 + t)^3 := by
    have hx := mul_le_mul_of_nonneg_right (h t ht) (Real.exp_pos (d*t)).le
    rw [mul_assoc A, mul_assoc (C * _), ← Real.exp_add, ← Real.exp_add,
        show -d*t + d*t = 0 by ring, Real.exp_zero, mul_one,
        show -b*t + d*t = (d-b)*t by ring] at hx
    exact hx
  have hl := Real.pow_div_factorial_le_exp ((d-b)*t) (by positivity) 4
  norm_num [Nat.factorial] at hl
  have hu : A * (((d-b)*t)^4 / 24) ≤ C * (2*t)^3 := by
    refine (mul_le_mul_of_nonneg_left hl ha.le).trans (hex.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hc
    gcongr
    linarith
  have h4 := mul_lt_mul_of_pos_right h3 (show 0 < t ^ 3 by positivity)
  linarith only [h4, hu]

/-- The negative derivative on the positive half-line. A vacuum atom is harmless. -/
def flux (ν : Measure ℝ) (t : ℝ) := ∫ E in Ioi (0:ℝ), E * Real.exp (-E * t) ∂ν

theorem finite_flux (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun E => E * Real.exp (-E * t)) (Ioi (0:ℝ)) ν := by
  have hcont : Continuous (fun E : ℝ => E * Real.exp (-E * t)) :=
    continuous_id.mul ((continuous_id.neg.mul continuous_const).rexp)
  refine (integrable_const (μ := ν.restrict (Ioi 0)) (1 / t)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  have hx' : 0 < x := hx
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx' (Real.exp_pos _)), neg_mul,
      Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) ht).mpr
  linarith [Real.add_one_le_exp (x*t)]

theorem lower (ν : Measure ℝ) [IsFiniteMeasure ν] (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a)
    (hint : IntegrableOn (fun E => E * Real.exp (-E * t)) (Ioi (0:ℝ)) ν) :
    ν.real (Icc a b) * a * Real.exp (-b*t) ≤ flux ν t := by
  have hs : Icc a b ⊆ Ioi (0 : ℝ) := fun _ h => lt_of_lt_of_le ha h.1
  have hh : ∀ E ∈ Icc a b, a * Real.exp (-b*t) ≤ E * Real.exp (-E*t) := by
    intro E hE
    have hle : -b*t ≤ -E*t := mul_le_mul_of_nonneg_right (neg_le_neg hE.2) ht
    exact mul_le_mul hE.1 (Real.exp_monotone hle) (Real.exp_pos _).le (ha.le.trans hE.1)
  have hm := setIntegral_mono_on (f := fun _ : ℝ => a * Real.exp (-b*t))
    (integrable_const (μ := ν.restrict (Icc a b)) _)
    (hint.mono_set hs) measurableSet_Icc hh
  rw [setIntegral_const, smul_eq_mul, ← mul_assoc] at hm
  apply hm.trans
  refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall fun _ hx => hs hx)
  filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  exact mul_nonneg (le_of_lt hx) (Real.exp_pos _).le

/-- The polynomially corrected Ward estimate for a single spectral measure. -/
def Decay (ν : Measure ℝ) (μ : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d < μ / 2 → ∃ C R : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, R ≤ t → flux ν t ≤ C * (1+t)^3 * Real.exp (-d*t)

theorem exclude (ν : Measure ℝ) [IsFiniteMeasure ν] (μ : ℝ) (hμ : 0 < μ)
    (hd : Decay ν μ) : ν (Ioo 0 (μ / 2)) = 0 := by
  have hole (a b : ℝ) (ha : 0 < a) (hb : b < μ / 2) : ν (Icc a b) = 0 := by
    by_contra hn
    have hp : 0 < ν.real (Icc a b) :=
      lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hn).symm
    obtain ⟨d,hl,hu⟩ := exists_between (show max b 0 < μ / 2 from
      max_lt hb (by linarith))
    obtain ⟨C,R,hC,h⟩ := hd d (lt_of_le_of_lt (le_max_right _ _) hl) hu
    refine rates _ C b d (max R 1) (mul_pos hp ha)
      (lt_of_le_of_lt (le_max_left _ _) hl) hC ?_
    intro t ht
    have ht0 := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    exact (lower ν t a b ht0.le ha (finite_flux ν t ht0)).trans (h t (le_trans (le_max_left _ _) ht))
  let s : ℕ → Set ℝ := fun n => Icc (1 / ((n:ℝ) + 1)) (μ/2 - 1 / ((n:ℝ) + 1))
  have hn (n : ℕ) : ν (s n) = 0 := hole _ _ (by positivity) (sub_lt_self _ (by positivity))
  refine measure_mono_null ?_ (measure_iUnion_null hn)
  intro x hx
  obtain ⟨n,hh⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.mpr hx.2))
  exact mem_iUnion.mpr ⟨n,(lt_min_iff.mp hh).1.le, by linarith [(lt_min_iff.mp hh).2]⟩

/-- The word-by-word proof concludes an operator identity on the complete space.
The map P is instantiated by the physical projection of the open interval. -/
theorem full {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (W : Set H) (hW : Dense (Submodule.span ℂ W : Set H))
    (μ : ℝ) (hμ : 0 < μ) (P : H →L[ℂ] H)
    (ν : H → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)]
    (hspec : ∀ v ∈ W, ‖P v‖^2 = (ν v).real (Ioo 0 (μ / 2)))
    (hd : ∀ v ∈ W, Decay (ν v) μ) : P = 0 := by
  apply ContinuousLinearMap.ext_on hW
  intro v hv
  have h := hspec v hv
  rw [(measureReal_eq_zero_iff).mpr (exclude (ν v) μ hμ (hd v hv))] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- Nonzero positive-energy weight always meets a finite-energy window
separated from the vacuum, even without any gap. -/
theorem witness (ν : Measure ℝ) (h : ν (Ioi 0) ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ ν (Icc a b) ≠ 0 := by
  by_contra hn
  push_neg at hn
  let s : ℕ × ℕ → Set ℝ := fun ij => Icc (1 / ((ij.1:ℝ) + 1)) (ij.2:ℝ)
  have hzero (ij : ℕ × ℕ) : ν (s ij) = 0 := hn _ _ (by positivity)
  apply h
  refine measure_mono_null ?_ (measure_iUnion_null hzero)
  intro x hx
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (show 0 < x from hx)
  obtain ⟨j,hj⟩ := exists_nat_gt x
  exact mem_iUnion.mpr ⟨(i,j),hi.le,hj.le⟩

#print axioms rates
#print axioms finite_flux
#print axioms lower
#print axioms exclude
#print axioms full
#print axioms witness
end WardSpectrum
