import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Positive spectral weight at small energies from integer heat moments.
The input power bounds on the correlation are proved analytically in the
forest-gauge paper. The measure may also have mass at zero.
-/
noncomputable section
namespace ForestSpectrum
open MeasureTheory Real Set

theorem row_budget {q a b c a' b' a'' : ℕ}
    (ha : a ≤ 2*q) (hb : b ≤ 2*q) (hc : c ≤ 2*q)
    (ha' : a' ≤ a + 2*c) (hb' : b' ≤ b + 2*c) (ha'' : a'' ≤ a' + 2*b') :
    a'' ≤ 18*q := by omega

/-- Score approximation after applying the lattice Green form. -/
theorem score {V X Y B M : ℝ} (hx : X ≤ V) (hy : Y ≤ V) (hb : B = M*V) :
    X + Y - 2*B ≤ 2*(1-M)*V := by nlinarith only [hx,hy,hb]

def heat (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ E in Ioi (0:ℝ), exp (-E*t) ∂ν

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem finite {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun E => exp (-E*t)) (Ioi (0:ℝ)) ν := by
  have hcont : Continuous (fun E : ℝ => exp (-E*t)) :=
    (continuous_id.neg.mul continuous_const).rexp
  refine (integrable_const (μ := ν.restrict (Ioi 0)) (1:ℝ)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := (0:ℝ)))] with E h
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt h)) ht)

theorem low {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ν.real (Ioc 0 s) * exp (-s*t) ≤ heat ν t := by
  have hsub : Ioc 0 s ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have hsmall : ∀ E ∈ Ioc 0 s, exp (-s*t) ≤ exp (-E*t) :=
    fun _ h => exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg h.2) ht)
  have hbound := setIntegral_mono_on (f := fun _ : ℝ => exp (-s*t))
    (integrable_const (μ := ν.restrict (Ioc 0 s)) _)
    ((finite ν ht).mono_set hsub) measurableSet_Ioc hsmall
  rw [setIntegral_const,smul_eq_mul] at hbound
  refine hbound.trans (setIntegral_mono_set (finite ν ht) ?_
    (Filter.Eventually.of_forall fun _ h => hsub h))
  exact Filter.Eventually.of_forall fun _ => (exp_pos _).le

theorem high {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    heat ν (2*t) ≤ ν.real (Ioc 0 s) + exp (-s*t)*heat ν t := by
  have hsub : Ioc 0 s ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have hi : IntegrableOn ((Ioc 0 s).indicator (fun _ => (1:ℝ))) (Ioi 0) ν :=
    (integrable_const (μ := ν.restrict (Ioi 0)) (1:ℝ)).indicator measurableSet_Ioc
  have he : IntegrableOn (fun E => exp (-s*t) * exp (-E*t)) (Ioi 0) ν :=
    (finite ν ht).const_mul _
  have hp : ∀ E ∈ Ioi (0:ℝ), exp (-E*(2*t)) ≤
        (Ioc 0 s).indicator (fun _ => (1:ℝ)) E + exp (-s*t)*exp (-E*t) := by
    intro E hE
    by_cases h : E ≤ s
    · rw [indicator_of_mem (show E ∈ Ioc 0 s from ⟨hE,h⟩)]
      have h' : -E*(2*t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hE)) (by positivity)
      exact (exp_le_one_iff.mpr h').trans (le_add_of_nonneg_right (by positivity))
    · rw [indicator_of_not_mem (show E ∉ Ioc 0 s from fun h' => h h'.2),zero_add,← exp_add]
      exact exp_monotone (by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) ht])
  have hbound := setIntegral_mono_on (finite ν (show 0 ≤ 2*t by positivity))
    (hi.add he) measurableSet_Ioi hp
  simp only [Pi.add_apply] at hbound
  rw [integral_add hi he, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at hbound
  exact hbound

/-- Integer lags suffice. The conclusion is a pair of uniform quadratic
bounds on the positive energy mass, with the vacuum endpoint omitted. -/
theorem tauberian {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (lower : ∀ n : ℕ, 0 < n → c ≤ heat ν n * (n:ℝ)^2)
    (upper : ∀ n : ℕ, 0 < n → heat ν n * (n:ℝ)^2 ≤ C) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      a*s^2 ≤ ν.real (Ioc 0 s) ∧ ν.real (Ioc 0 s) ≤ b*s^2 := by
  let K := 1 + 8*C/c
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hsmall : exp (-K) * C ≤ c/8 := by
    rw [exp_neg, inv_mul_eq_div, div_le_div_iff₀ (exp_pos K) (by norm_num : (0:ℝ) < 8)]
    have h0 : 8*C/c ≤ exp K := le_trans (by dsimp [K]; linarith) (add_one_le_exp K)
    linarith only [(div_le_iff₀ hc).mp h0]
  refine ⟨(c/8)/(K+1)^2, C*exp (K+1), by positivity, by positivity, ?_⟩
  intro s hs hs'
  let n := ⌈K/s⌉₊
  have hsn : K ≤ (n:ℝ)*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsn' : (n:ℝ)*s ≤ K+1 := by
    have ha := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ K/s by positivity)).le hs.le
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at ha
    exact ha.trans (add_le_add_left hs' _)
  have hmid : 1 ≤ (n:ℝ)*s := hK.trans hsn
  have hhi := upper n hn
  have hlo := lower (2*n) (by omega)
  push_cast at hlo
  have herr : exp (-s*n) * (heat ν n * (n:ℝ)^2) ≤ c/8 := by
    refine le_trans (mul_le_mul_of_nonneg_left hhi (exp_pos _).le) ?_
    exact le_trans (mul_le_mul_of_nonneg_right
      (exp_monotone (by linarith only [hsn] : -s*n ≤ -K)) hC.le) hsmall
  have hm : 0 ≤ ν.real (Ioc 0 s) := measureReal_nonneg
  constructor
  · have htail := mul_le_mul_of_nonneg_right (high ν hn'.le s)
      (sq_nonneg (n:ℝ))
    have hcore : c/8 ≤ ν.real (Ioc 0 s) * (n:ℝ)^2 := by
      linarith only [htail,hlo,herr]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (K+1)^2)]
    calc
      _ ≤ ν.real (Ioc 0 s) * (n:ℝ)^2 * s^2 :=
        mul_le_mul_of_nonneg_right hcore (sq_nonneg _)
      _ = ν.real (Ioc 0 s) * ((n:ℝ)*s)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) hm
  · have hv := (mul_le_mul_of_nonneg_right (low ν hn'.le s)
        (sq_nonneg (n:ℝ))).trans hhi
    have hh := mul_le_mul_of_nonneg_right hv (exp_pos (s*n)).le
    rw [show ν.real (Ioc 0 s) * exp (-s*n) * (n:ℝ)^2 * exp (s*n) =
        ν.real (Ioc 0 s) * (n:ℝ)^2 by
          rw [neg_mul,exp_neg]; field_simp] at hh
    calc
      _ ≤ ν.real (Ioc 0 s) * ((n:ℝ)*s)^2 := le_mul_of_one_le_right hm (by nlinarith)
      _ = ν.real (Ioc 0 s) * (n:ℝ)^2 * s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
        (exp_monotone (by linarith only [hsn'] : s*n ≤ K+1)) hC.le)) (sq_nonneg _)

#print axioms row_budget
#print axioms score
#print axioms finite
#print axioms low
#print axioms high
#print axioms tauberian
end ForestSpectrum
