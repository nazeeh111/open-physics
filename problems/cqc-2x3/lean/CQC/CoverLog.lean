import CQC.CoverPlane
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

/-! Rational one-sided estimates of the integrated supporting-plane test. -/
noncomputable section
namespace CQC.Cover.Log
open CQC.Cover.Plane Set MeasureTheory intervalIntegral

def atanh (x : ℝ) := (Real.log (1+x) - Real.log (1-x)) / 2
def integrand (x t : ℝ) := x/(1-x^2*t^2)

theorem den_pos {x : ℝ} (hx : 0 ≤ x) (h : x < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < 1 - x^2*t^2 := by
  have a : 0 ≤ x*t := mul_nonneg hx ht.1
  have b : x*t < 1 := by nlinarith [ht.2]
  nlinarith [mul_nonneg (show 0 ≤ x*t by exact a) (show 0 ≤ 1-x*t by linarith)]

theorem deriv_atanh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun p => atanh (x*p)) (integrand x t) t := by
  have a : 0 < 1+x*t := by have ht' := ht.1; positivity
  have b : 0 < 1-x*t := by nlinarith [ht.2]
  have v := (hasDerivAt_id' t).const_mul x
  have u := (((v.const_add 1).log a.ne').sub ((v.const_sub 1).log b.ne')).div_const (2:ℝ)
  unfold atanh integrand
  convert u using 1
  rw [show 1 - x^2*t^2 = (1+x*t)*(1-x*t) by ring]
  field_simp
  ring

theorem integrand_int {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    IntervalIntegrable (integrand x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold integrand
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ ht => (den_pos hx h ht).ne')

theorem integral_atanh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    (∫ t in (0:ℝ)..1, integrand x t) = atanh x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:= fun p => atanh (x*p))
    (fun p hp => deriv_atanh hx h (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hp))
    (integrand_int hx h)]
  simp [atanh]

def partialSum (x : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x^(2*m+1) / ((2*m+1:ℕ):ℝ) + partialSum x (m+1) n

def piece (x t : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x^(2*m+1) * t^(2*m) + piece x t (m+1) n

theorem piece_cont (x : ℝ) (m n : ℕ) : Continuous (fun t => piece x t m n) := by
  induction n generalizing m with
  | zero => simp only [piece]; exact continuous_const
  | succ n ih =>
    simp only [piece]
    exact Continuous.add (by fun_prop) (ih _)

theorem integral_piece (x : ℝ) (m n : ℕ) :
    (∫ t in (0:ℝ)..1, piece x t m n) = partialSum x m n := by
  induction n generalizing m with
  | zero => simp [piece, partialSum]
  | succ n ih =>
    simp only [piece, partialSum]
    rw [intervalIntegral.integral_add (by
      exact (show Continuous (fun t : ℝ => x^(2*m+1)*t^(2*m)) by fun_prop).intervalIntegrable _ _)
      ((piece_cont x _ _).intervalIntegrable _ _), ih, intervalIntegral.integral_const_mul,
      integral_pow]
    push_cast
    simp
    ring

theorem piece_error (x t : ℝ) (m n : ℕ) :
    (1-x^2*t^2) * piece x t m n =
      x^(2*m+1)*t^(2*m) - x^(2*(m+n)+1)*t^(2*(m+n)) := by
  induction n generalizing m with
  | zero => simp [piece]
  | succ n ih =>
    rw [piece, mul_add, ih, show m+1+n = m+n.succ by omega]
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, show 2*(m+1) = 2*m+2 by omega,
        pow_add x (2*m+1), pow_add t (2*m)]
    simp only [Nat.succ_eq_add_one]
    ring

theorem partial_bounds {x : ℝ} (hx : 0 ≤ x) (h : x < 1) (n : ℕ) :
    partialSum x 0 n ≤ atanh x ∧
    atanh x ≤ partialSum x 0 n + x^(2*n+1)/(1-x) := by
  let r := x^(2*n+1)/(1-x)
  have e : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ integrand x t - piece x t 0 n ∧
      integrand x t - piece x t 0 n ≤ r := by
    intro t ht
    have hp := den_pos hx h ht
    have h0 := ht.1
    have h1 := ht.2
    have eq : integrand x t - piece x t 0 n = x^(2*n+1)*t^(2*n)/(1-x^2*t^2) := by
      unfold integrand
      rw [div_sub' hp.ne']
      have v := piece_error x t 0 n
      simp only [Nat.mul_zero, Nat.zero_add, pow_one, pow_zero, mul_one] at v
      congr 1
      linarith
    rw [eq]
    refine ⟨by positivity, div_le_div₀ (by positivity) ?_ (by linarith) ?_⟩
    · exact mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ h0 h1)
    · have h2 : t^2 ≤ 1 := (square_mem ht).2
      nlinarith [mul_le_of_le_one_right (sq_nonneg x) h2]
  have h0 := (piece_cont x 0 n).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have h1 := integrand_int hx h
  have hl := intervalIntegral.integral_mono_on zero_le_one h0 h1
    (fun t ht => sub_nonneg.mp (e t ht).1)
  have hc : IntervalIntegrable (fun _ : ℝ => r) volume 0 1 := _root_.intervalIntegrable_const
  have hu := intervalIntegral.integral_mono_on zero_le_one h1 (h0.add hc)
    (fun t ht => by linarith [(e t ht).2])
  rw [integral_piece, integral_atanh hx h] at hl
  rw [integral_atanh hx h, integral_add h0 hc,
      integral_piece, intervalIntegral.integral_const, sub_zero, one_smul] at hu
  exact ⟨hl,hu⟩

theorem integral_sign {x z r : ℝ} (hx : 0 < x) (hz : x < z) (hr : 0 < r)
    (hd : x^2+z^2 < 1) (hl : r^2 ≤ x^2+z^2)
    (hs : (z-x)*atanh r + r*atanh x > r*atanh z) :
    0 < signIntegral (x^2) (z^2) (x^2+z^2+x*z) := by
  have hzp := hx.trans hz
  have ax : x < 1 := by nlinarith [sq_nonneg z]
  have az : z < 1 := by nlinarith [sq_nonneg x]
  have ar : r < 1 := by nlinarith
  have i := (integrand_int hr.le ar).const_mul (z-x)
  have j := (integrand_int hx.le ax).const_mul r
  have k := (integrand_int hzp.le az).const_mul r
  have m := (Plane.integrable (sq_nonneg x) (sq_nonneg z) hd (x^2+z^2+x*z)).const_mul
    ((z-x)*r*(x*z))
  have hz' := sub_pos.mpr hz
  have cmp := intervalIntegral.integral_mono_on zero_le_one ((i.add j).sub k) m
    (by
      intro p hp
      dsimp [integrand]
      have dx := den_pos hx.le ax hp
      have dz := den_pos hzp.le az hp
      have dr := den_pos hr.le ar hp
      have ds : 0 < 1-(x^2+z^2)*p^2 := by
        nlinarith [mul_le_of_le_one_right (add_nonneg (sq_nonneg x) (sq_nonneg z))
                    (square_mem hp).2]
      have u := kernel_identity x z (p^2) ds.ne' dx.ne' dz.ne'
      have v : r / (1-r^2*p^2) ≤ r / (1-(x^2+z^2)*p^2) :=
        div_le_div_of_nonneg_left hr.le ds (by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg p)])
      have a : z/(1-z^2*p^2) - x/(1-x^2*p^2) =
          (z-x) * ((1+x*z*p^2)/((1-x^2*p^2)*(1-z^2*p^2))) := by
        field_simp
        ring
      rw [mul_assoc, mul_assoc, ← u]
      simp only [div_eq_mul_inv] at v a ⊢
      have ab := congrArg (fun t : ℝ => r*t) a
      dsimp only at ab
      linarith only [mul_le_mul_of_nonneg_left v hz'.le, ab])
  rw [integral_sub (i.add j) k, integral_add i j] at cmp
  simp only [intervalIntegral.integral_const_mul, integral_atanh hx.le ax, integral_atanh hzp.le az,
    integral_atanh hr.le ar] at cmp
  have hv := (sub_pos.mpr hs).trans_le cmp
  exact pos_of_mul_pos_right hv (by positivity)

end CQC.Cover.Log
