import CQC.TestLog
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Exact variational kernel on the unit interval. This is the
inverse logarithmic mean, with the equal-eigenvalue case separated. -/
noncomputable section
namespace CQC.Testing.Trial
open Finset MeasureTheory
open scoped ComplexConjugate

def chord (a b t : ℝ) := t*a+(1-t)*b

theorem chord_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < chord a b t := by
  rcases ht.1.eq_or_lt with e|e
  · simpa [chord,← e] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos e ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)

theorem entry_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ContinuousOn (fun t => c/chord a b t) (Set.Icc 0 1) :=
  continuousOn_const.div (by unfold chord; fun_prop) (fun _ ht => (chord_pos ha hb ht).ne')

theorem entry_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (∫ t in (0:ℝ)..1, c/chord a b t) = c/Fisher.logMean a b := by
  rw [Fisher.logMean,if_neg (not_or.mpr ⟨ha.ne',hb.ne'⟩)]
  by_cases h : a = b
  · rw [if_pos h]
    subst b
    have e (t : ℝ) : chord a a t = a := by unfold chord; ring
    simp_rw [e]
    simp
  rw [if_neg h]
  have he := sub_ne_zero.mpr h
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => c*Real.log (chord a b x)/(a-b)) (c/chord a b t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hp := chord_pos ha hb ht
    have hx := hasDerivAt_id' t
    have hy : HasDerivAt (chord a b) (a-b) t := by
      apply ((hx.mul_const a).add ((hx.const_sub 1).mul_const b)).congr_deriv
      ring
    apply (((hy.log hp.ne').const_mul c).div_const (a-b)).congr_deriv
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((entry_cont ha hb c).intervalIntegrable_of_Icc zero_le_one)]
  simp only [chord,one_mul,sub_self,zero_mul,add_zero,sub_zero,zero_add,div_div_eq_mul_div]
  ring

variable {ι : Type*} [Fintype ι]

def curve (d : ι → ℝ) (N : ι → ι → ℂ) (t : ℝ) :=
  ∑ i, ∑ j, ‖N i j‖^2 / chord (d i) (d j) t

theorem curve_integral {d : ι → ℝ} (h : ∀ i, 0 < d i) (N : ι → ι → ℂ) :
    IntervalIntegrable (curve d N) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, curve d N t) = Fisher.energy d N := by
  have h1 (i j : ι) (_ : j ∈ univ) : IntervalIntegrable
      (fun t => ‖N i j‖^2 / chord (d i) (d j) t) volume 0 1 :=
    (entry_cont (h i) (h j) _).intervalIntegrable_of_Icc zero_le_one
  have h2 (i : ι) (_ : i ∈ univ) : IntervalIntegrable
      (fun t => ∑ j, ‖N i j‖^2 / chord (d i) (d j) t) volume 0 1 := by
    exact (continuousOn_finset_sum _ (fun j _ => entry_cont (h i) (h j) _)).intervalIntegrable_of_Icc
      zero_le_one
  constructor
  · exact (continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _
      (fun j _ => entry_cont (h i) (h j) (‖N i j‖^2)))).intervalIntegrable_of_Icc zero_le_one
  unfold curve Fisher.energy
  rw [intervalIntegral.integral_finset_sum h2]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum (h1 i)]
  exact sum_congr rfl fun j _ => entry_integral (h i) (h j) _

theorem entry_price (v w : ℂ) {c : ℝ} (h : 0 < c) :
    2*(conj v*w).re - c*‖w‖^2 ≤ ‖v‖^2/c := by
  rw [le_div_iff₀ h]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,
    Complex.conj_im]
  linarith only [sq_nonneg (v.re - c*w.re),sq_nonneg (v.im - c*w.im)]

end CQC.Testing.Trial
