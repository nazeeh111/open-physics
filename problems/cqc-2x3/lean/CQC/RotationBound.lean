import CQC.RotationSchur
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Coefficient errors after interpolation, and the quantitative passage
from the angular and skew reserves to measured variances in bits.
-/

noncomputable section
namespace CQC.Rotation
open Finset

theorem shear_isometry (x a u v : ℝ) (ha : a^2+x^2 = 1) :
    (u+x*v)^2+(a*v)^2 = u^2+2*x*u*v+v^2 := by
  linear_combination v^2 * ha

theorem trig_bounds {c d u v : ℝ} (h1 : c^2+d^2 = 1)
    (h2 : u^2+v^2 = 1) :
    |d*v| ≤ 1-c*u ∧ (c*v+d*u)^2 + (c*v-d*u)^2 ≤ 4*(1-c*u) := by
  constructor
  · rw [abs_le]
    constructor
    · linarith [sq_nonneg (c-u), sq_nonneg (d+v)]
    · linarith [sq_nonneg (c-u), sq_nonneg (d-v)]
  · have j : (c*v+d*u)^2 + (c*v-d*u)^2 =
        2*d^2 + 2*v^2 - 4*(d*v)^2 := by
      linear_combination 2*v^2 * h1 + 2*d^2 * h2
    linarith [sq_nonneg (c-u), sq_nonneg (d*v)]

theorem offdiag_charge {r u v a b g h m : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ m)
    (huv : u^2+v^2 ≤ 4*r)
    (ha : |a| ≤ m) (hb : |b| ≤ m)
    (hg : 0 ≤ g) (hh : h^2 ≤ g^2*r) :
    (a*u+h)^2 + (b*v)^2 ≤ (2*m+g)^2*r := by
  have a2 : a^2 ≤ m^2 := by nlinarith [sq_abs a, abs_nonneg a]
  have b2 : b^2 ≤ m^2 := by nlinarith [sq_abs b, abs_nonneg b]
  have aa := mul_le_mul_of_nonneg_right a2 (sq_nonneg u)
  have bb := mul_le_mul_of_nonneg_right b2 (sq_nonneg v)
  have mm := mul_le_mul_of_nonneg_left huv (sq_nonneg m)
  have au : (a*u)^2 + (b*v)^2 ≤ 4*m^2*r := by linarith
  have c : (a*u*h)^2 ≤ (2*m*g*r)^2 := by
    have u1 : (a*u)^2 ≤ 4*m^2*r := by linarith [sq_nonneg (b*v)]
    have h' := mul_le_mul u1 hh (sq_nonneg h) (by positivity)
    linarith
  have hpos : 0 ≤ 2*m*g*r := by positivity
  have c' : a*u*h ≤ 2*m*g*r := by nlinarith
  linarith

theorem charge_matrix {r d₀ d₁ d₂ a b e c : ℝ}
    (h₁ : 0 ≤ d₁) (hr : 0 ≤ r)
    (ha : |a| ≤ r*d₀) (hb : sq b e ≤ r*d₁^2) (hc : |c| ≤ d₂)
    (x y z w : ℝ) :
    0 ≤ form (a+r*(d₀+d₁)) b e (c+d₁+d₂) x y z w := by
  have l := (abs_le.mp ha).1
  have t := (abs_le.mp hc).1
  apply charge (d:=r) hr h₁ h₁ _ _ _ x y z w
  · linarith
  · linarith
  · linarith

theorem three_norms {h k n q : ℝ} (hq : 0 ≤ q) (hu : q ≤ h+k+n) :
    q^2 ≤ 3*(h^2+k^2+n^2) := by
  have hn : q^2 ≤ (h+k+n)^2 := by nlinarith
  linarith [sq_nonneg (h-k),sq_nonneg (k-n),sq_nonneg (h-n)]

theorem variance_cap {vx vz h k n q : ℝ}
    (hx : vx ≤ 4*n^2) (hz : vz ≤ 16*q^2)
    (hq : 0 ≤ q) (hu : q ≤ h+k+n) :
    vx+vz ≤ 52*(h^2+k^2+n^2) := by
  have ht := three_norms hq hu
  linarith [sq_nonneg h,sq_nonneg k]

theorem lower_at_corner {vx vz h k n q v cost gram : ℝ}
    (hx : vx ≤ 4*n^2) (hz : vz ≤ 16*q^2)
    (hq : 0 ≤ q) (hu : q ≤ h+k+n)
    (hv : 3/4*n^2 ≤ v)
    (hg : 0 ≤ gram)
    (hc : gram+(2*h^2+k^2+v)/10000 ≤ cost) :
    (vx+vz)/1000000 ≤ cost := by
  have a := variance_cap hx hz hq hu
  linarith [sq_nonneg h,sq_nonneg k,sq_nonneg n]

theorem averaged_cost {ι : Type} [Fintype ι] (weight cost : ι → ℝ)
    {target : ℝ}
    (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (h : ∀ i, target ≤ cost i) :
    target ≤ ∑ i, weight i * cost i := by
  calc
    target = (∑ i, weight i)*target := by rw [hs, one_mul]
    _ = ∑ i, weight i * target := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i)

theorem gap_in_bits {ι : Type} [Fintype ι] (weight cost : ι → ℝ)
    {g vx vz z : ℝ}
    (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (h : ∀ i, (vx+vz)/1000000 ≤ cost i)
    (hz : ∑ i, weight i * cost i ≤ 1-z)
    (ht : Real.exp (-(Real.log 2*g)) ≤ z) :
    (vx+vz)/(1000000*Real.log 2) ≤ g := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (averaged_cost weight cost hn hs h).trans hz
  have h2 := (Real.add_one_le_exp (-(Real.log 2*g))).trans ht
  rw [div_le_iff₀ (by positivity)]
  linarith

end CQC.Rotation
