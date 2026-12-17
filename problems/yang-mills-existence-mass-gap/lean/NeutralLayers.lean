import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities used in the plane construction. The Hilbert space
bounds, reflection inequality and group actions remain analytic inputs.
-/
namespace NeutralLayers
open Finset
open scoped BigOperators

theorem bond_cost (a b : ℝ) :
    1-a*b = (1-a^2)/2 + (1-b^2)/2 + (a-b)^2/2 := by ring

theorem inverse_bound (j v : ℝ) (hj : 0 < j)
    (h : 0 ≤ j/2-j^2*v) : v ≤ 1/(2*j) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*j)]
  apply le_of_mul_le_mul_left _ hj
  nlinarith

theorem mode_square (n q r c j : ℝ)
    (hj : 0 < j) (hc : 0 ≤ c) (hr : 0 ≤ r) (hq : q ≤ c)
    (hrb : r ≤ 1/(2*j)) (hcs : n^2 ≤ q*r) :
    2*j*n^2 ≤ c := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*j)).mp hrb
  have h₁ := mul_le_mul_of_nonneg_right hq hr
  have h₂ := mul_le_mul_of_nonneg_left (le_trans hcs h₁) (show 0 ≤ 2*j by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h hc]

variable {I : Type*}

theorem weighted_extensions (s : Finset I) (w x : I → ℝ) (a b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ≤ b) :
    (a-b) * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, (a-x i)*w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hx i hi) a) (hw i hi)

theorem plane_product (x y z a : ℝ)
    (ha : 0 ≤ a) (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    a^3 ≤ x*y*z := by
  rw [pow_succ, pow_two]
  exact mul_le_mul (mul_le_mul hx hy ha (ha.trans hx)) hz
    ha (mul_nonneg (ha.trans hx) (ha.trans hy))

theorem exceptional_event (u v w : ℝ)
    (hu : u ≤ 1/8) (hv : v ≤ 1/8) (hw : w ≤ 1/8) :
    1/2 ≤ 1-(u+v+w) := by linarith

theorem dense_plane (H k e f W : ℝ)
    (hH : 0 < H) (he : 0 ≤ e) (hW : H/4 ≤ W)
    (hk : k ≤ H/128) (h : (W-k+1)*e ≤ k*f) :
    e ≤ (128*k*f)/(31*H) := by
  rw [le_div_iff₀ (by positivity : 0 < 31*H)]
  nlinarith [mul_le_mul_of_nonneg_right hW he, mul_le_mul_of_nonneg_right hk he]

theorem sparse_plane (x y z L U : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxL : x ≤ L) (hyU : y ≤ U) (hzU : z ≤ U) :
    x*y*z ≤ L*U^2 := by
  rw [mul_assoc, pow_two]
  exact mul_le_mul hxL (mul_le_mul hyU hzU hz (hy.trans hyU))
    (mul_nonneg hy hz) (hx.trans hxL)

theorem numerical_margin :
    1 < 4*(3/4-(1:ℝ)/128)^3 ∧
    1 < 128*(3/4-(1:ℝ)/128)^6 := by
  constructor <;> norm_num

theorem many_good (s : Finset I) (n q : I → ℝ) (c : ℝ)
    (hc : 0 < c) (hn : ∀ i ∈ s, n i ≤ 1) (hq : ∀ i ∈ s, 0 ≤ q i)
    (budget : ∑ i ∈ s, q i ≤ c * ∑ i ∈ s, n i)
    (good : I → ℝ) (hg : ∀ i ∈ s,
      good i = if 0 < n i ∧ q i ≤ 2*c*n i then 1 else 0) :
    (∑ i ∈ s, n i) ≤ 2 * ∑ i ∈ s, good i := by
  have hb : ∀ i ∈ s, 2*c*n i ≤ q i + 2*c*good i := by
    intro i hi
    rw [hg i hi]
    split
    · nlinarith [mul_le_mul_of_nonneg_left (hn i hi) hc.le, hq i hi]
    · rename_i h
      by_cases hpos : 0 < n i
      · have : ¬ q i ≤ 2*c*n i := fun ht => h ⟨hpos,ht⟩
        linarith
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hpos), hq i hi]
  have h := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ hc
  nlinarith

theorem invariant_orbits (H b a o : ℝ) (hh : 0 < H)
    (covered : a ≤ 48*H^3*o) (retained : b ≤ 2*a) :
    b/(96*H^3) ≤ o := by
  rw [div_le_iff₀ (by positivity : 0 < 96*H^3)]
  nlinarith

#print axioms bond_cost
#print axioms inverse_bound
#print axioms mode_square
#print axioms weighted_extensions
#print axioms plane_product
#print axioms exceptional_event
#print axioms dense_plane
#print axioms sparse_plane
#print axioms numerical_margin
#print axioms many_good
#print axioms invariant_orbits

end NeutralLayers
