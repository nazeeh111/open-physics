import CQC.VerticalTail
import CQC.TrialMoments
import Mathlib.Tactic.LinearCombination

/-! The two reciprocal coefficients in the signed matrix trial.
For a nonnegative argument, the series for d and for -e are
nonnegative, with the same geometric tail. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset Set CQC.MomentLift CQC.Testing.Trial CQC.Small

variable {z : ℝ}

theorem mean_d (hz : 0 ≤ z) (hd : z^2 < 1) :
    Mean (fun r => r*R r (z^2)) (d z) := by
  by_cases h : z = 0
  · subst z
    have he := mean_power 1
    norm_num [d,R] at he ⊢
    exact he
  have hp := sq_pos_of_ne_zero h
  have hm := ((mean_R hp.le hd).sub (mean_const 1)).times (z^2)⁻¹
  rw [CQC.Hidden.f,Real.sqrt_sq hz,← div_eq_mul_inv] at hm
  rw [d,if_neg h]
  have hi := Mean.mk (continuousOn_id.mul (continuous_R hp.le hd))
  have e (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : r*R r (z^2) = (R r (z^2)-1)*(z^2)⁻¹ := by
    have he := den hr hp.le hd
    unfold R
    field_simp
    ring
  refine ⟨hi.1,?_⟩
  exact le_antisymm (hi.mono hm fun r hr => (e r hr).le)
    (hm.mono hi fun r hr => (e r hr).ge)

def dTerm (z : ℝ) (n : ℕ) := (z^2)^n/(2*(n:ℝ)+3)

def eTerm (z : ℝ) (n : ℕ) :=
  z*(z^2)^n*(1/(2*(n:ℝ)+5)-1/(3*(2*(n:ℝ)+3)))

theorem d_sum (hz : 0 ≤ z) (hd : z^2 < 1) : HasSum (dTerm z) (d z) := by
  refine moment_series (mean_d hz hd) (fun n => (z^2)^n) (fun _ => by positivity) ?_
  intro r hr
  have h := (hasSum_geometric_of_lt_one (mul_nonneg hr.1 (sq_nonneg z))
    ((mul_le_of_le_one_left (sq_nonneg z) hr.2).trans_lt hd)).mul_left r
  have e (n : ℕ) : r*(r*z^2)^n = r^(n+1)*(z^2)^n := by rw [mul_pow,pow_succ]; ring
  simpa only [e,R,one_div] using h

theorem h_d (z : ℝ) : H z = 1+z^2*d z := by
  by_cases h : z = 0
  · simp [h,H]
  rw [d,if_neg h,mul_div_cancel₀ _ (sq_pos_of_ne_zero h).ne']
  ring

theorem e_sum (hz : 0 ≤ z) (hd : z^2 < 1) : HasSum (eTerm z) (-e z) := by
  have ha := d_sum hz hd
  have hb := (hasSum_nat_add_iff' 1).mpr ha
  rw [sum_range_one,show dTerm z 0 = 1/3 by norm_num [dTerm]] at hb
  have hc := (hb.sub (ha.mul_left (z^2/3))).mul_left z⁻¹
  have eq (n : ℕ) : z⁻¹*(dTerm z (n+1)-z^2/3*dTerm z n) = eTerm z n := by
    have e₀ : z⁻¹*z^2 = z := by
      by_cases h : z = 0
      · simp [h]
      field_simp
      ring
    rw [dTerm,dTerm,eTerm,Nat.cast_add,Nat.cast_one,pow_succ,
      show 2*((n:ℝ)+1)+3 = 2*n+5 by ring]
    rw [mul_sub]
    simp only [div_eq_mul_inv,mul_inv_rev]
    linear_combination ((z^2)^n*((2*(n:ℝ)+5)⁻¹-(2*(n:ℝ)+3)⁻¹*3⁻¹))*e₀
  have ev : z⁻¹*(d z-1/3-z^2/3*d z) = -e z := by
    rw [e,h_d z,div_eq_mul_inv]
    ring
  simpa only [eq,ev] using hc

theorem curvature_enclosure (hz : 0 ≤ z) (hd : z^2 < 1) (n : ℕ) :
    (partialSum (dTerm z) n ≤ d z ∧
      d z ≤ partialSum (dTerm z) n + (z^2)^n/(1-z^2)) ∧
    (partialSum (eTerm z) n ≤ -e z ∧
      -e z ≤ partialSum (eTerm z) n + (z^2)^n/(1-z^2)) := by
  have hz1 : z ≤ 1 := by nlinarith only [hd,sq_nonneg (z-1)]
  have h (i : ℕ) : 0 ≤ eTerm z i ∧ eTerm z i ≤ (z^2)^i := by
    have ha : 0 < 2*(i:ℝ)+5 := by positivity
    have hb : 0 < 3*(2*(i:ℝ)+3) := by positivity
    have hc : 0 ≤ 1/(2*(i:ℝ)+5)-1/(3*(2*(i:ℝ)+3)) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le ha (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    have he : 1/(2*(i:ℝ)+5)-1/(3*(2*(i:ℝ)+3)) ≤ 1 := by
      apply le_trans (sub_le_self _ (by positivity))
      rw [div_le_iff₀ ha]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [eTerm]
    have hl := pow_nonneg (sq_nonneg z) i
    exact ⟨mul_nonneg (mul_nonneg hz hl) hc,
      (mul_le_of_le_one_right (mul_nonneg hz hl) he).trans (mul_le_of_le_one_left hl hz1)⟩
  refine ⟨truncation (d_sum hz hd) (fun i => by unfold dTerm; positivity) ?_
      (sq_nonneg _) hd n,
    truncation (e_sum hz hd) (fun i => (h i).1) (fun i => (h i).2) (sq_nonneg _) hd n⟩
  intro i
  exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem d_enclosure {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : s+t ≤ r)
    (hd : r < 1) (n : ℕ) :
    partialSum (termD s t) n ≤ D s t ∧
      D s t ≤ partialSum (termD s t) n + r^n/(1-r) :=
  truncation (series_D hs ht (hr.trans_lt hd))
    (fun i => div_nonneg (coefficient_pos hs ht i).1 (by positivity))
    (fun i => (coefficient_le hs ht i).1.trans (pow_le_pow_left₀ (add_nonneg hs ht) hr i))
    ((add_nonneg hs ht).trans hr) hd n

end CQC.Cover.Vertical
