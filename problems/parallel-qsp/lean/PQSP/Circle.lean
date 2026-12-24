import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Joukowski substitution, with both boundary zeros moved to the closed disk. -/
noncomputable section
open Finset Complex Metric
open scoped ComplexConjugate
namespace PQSP

def Lift (z w : ℂ) := w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ w^2+1 = 2*z*w

theorem lift_exists (z : ℂ) : ∃ w : ℂ, Lift z w := by
  obtain ⟨a,ha⟩ : ∃ a : ℂ, a^2 = z^2-1 := by
    by_cases h : z^2-1 = 0
    · exact ⟨0,by simp [h]⟩
    refine ⟨Complex.exp (Complex.log (z^2-1)/2), ?_⟩
    rw [sq, ← Complex.exp_add, show Complex.log (z^2-1)/2 + Complex.log (z^2-1)/2 =
      Complex.log (z^2-1) by ring, Complex.exp_log h]
  have he : (z+a)*(z-a) = 1 := by rw [← sq_sub_sq, ha]; ring
  have hn := mul_ne_zero_iff.mp (show (z+a)*(z-a) ≠ 0 by rw [he]; exact one_ne_zero)
  by_cases h : ‖z+a‖ ≤ 1
  · refine ⟨z+a,hn.1,h,?_⟩
    calc
      _ = 2*z*(z+a)+(a^2-(z^2-1)) := by ring
      _ = _ := by rw [ha]; ring
  · have hh : ‖z+a‖*‖z-a‖ = 1 := by rw [← norm_mul, he, norm_one]
    have hle : ‖z-a‖ ≤ 1 := by nlinarith [norm_nonneg (z-a)]
    refine ⟨z-a,hn.2,hle,?_⟩
    calc
      _ = 2*z*(z-a)+(a^2-(z^2-1)) := by ring
      _ = _ := by rw [ha]; ring

theorem unit_point {x : ℝ} (hx : |x| ≤ 1) : ∃ t : ℂ, ‖t‖ = 1 ∧ t.re = x := by
  have hp : 0 ≤ 1-x*x := by
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    nlinarith
  let t : ℂ := ⟨x,Real.sqrt (1-x*x)⟩
  have hh : ‖t‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x*x+Real.sqrt (1-x*x)*Real.sqrt (1-x*x) = 1
    rw [Real.mul_self_sqrt hp]; ring
  exact ⟨t, by nlinarith [norm_nonneg t], rfl⟩

def factor (w t : ℂ) := ‖t-w‖*‖conj t-w‖

theorem unit_factor {w z t : ℂ} (h : Lift z w) (ht : ‖t‖ = 1) :
    factor w t = 2 * ‖w‖ * ‖(t.re:ℂ)-z‖ := by
  have hp : t*conj t = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, ht]
    norm_num
  have hs : t+conj t = 2*(t.re:ℂ) := by
    apply Complex.ext <;> simp
    ring
  have e : (t-w)*(conj t-w) = 2*w*(z-(t.re:ℂ)) := by
    calc
      _ = t*conj t+w^2-(t+conj t)*w := by ring
      _ = _ := by rw [hp, hs, add_comm 1, h.2.2]; ring
  unfold factor
  rw [← norm_mul, e, norm_mul, norm_mul, norm_sub_rev z]
  norm_num

theorem outward {t w : ℂ} (ht : ‖t‖ = 1) (hw : ‖w‖ ≤ 1) {R : ℝ} (hr : 1 ≤ R) :
    ‖t-w‖ ≤ ‖(R:ℂ)*t-w‖ := by
  have e : ‖(R:ℂ)*t-w‖^2 - R*‖t-w‖^2 = (R-1)*(R*‖t‖^2 - ‖w‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im]
    ring
  rw [ht] at e
  have hp : 0 ≤ (R-1)*(R*1^2 - ‖w‖^2) :=
    mul_nonneg (by linarith) (by nlinarith [norm_nonneg w])
  nlinarith [mul_nonneg (show 0 ≤ R-1 by linarith) (sq_nonneg ‖t-w‖),
    norm_nonneg ((R:ℂ)*t-w), norm_nonneg (t-w)]

variable {ι : Type*}
def energy (w : ι → ℂ) (s : Finset ι) (t : ℂ) := ∏ i ∈ s, factor (w i) t
def weight (w : ι → ℂ) (s : Finset ι) := ∏ i ∈ s, 2*‖w i‖
def values (z : ι → ℂ) (s : Finset ι) (x : ℝ) := ∏ i ∈ s, ‖(x:ℂ)-z i‖

theorem weight_pos {z w : ι → ℂ} (hw : ∀ i, Lift (z i) (w i)) (s : Finset ι) :
    0 < weight w s := prod_pos fun i _ => mul_pos (by norm_num) (norm_pos_iff.mpr (hw i).1)

theorem boundary {z w : ι → ℂ} (hw : ∀ i, Lift (z i) (w i)) (s : Finset ι)
    {t : ℂ} (ht : ‖t‖ = 1) :
    energy w s t = weight w s * values z s t.re := by
  unfold energy weight values
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => unit_factor (hw i) ht

theorem outward_prod {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) (s : Finset ι)
    {t : ℂ} (ht : ‖t‖ = 1) {R : ℝ} (hr : 1 ≤ R) :
    energy w s t ≤ energy w s ((R:ℂ)*t) := by
  apply prod_le_prod (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i _
  unfold factor
  rw [map_mul,conj_ofReal]
  exact mul_le_mul (outward ht (hw i) hr)
    (outward (by simpa using ht : ‖conj t‖ = 1) (hw i) hr) (norm_nonneg _) (norm_nonneg _)

end PQSP
