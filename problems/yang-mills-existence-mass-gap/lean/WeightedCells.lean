import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic checks for "Time averages of rare transitions and the energy
cost of local square roots". Integration, the Schur multiplier norm,
operator domains, matching assumptions and field theory are not
formalized in this file.
-/

open Finset
namespace WeightedCells
variable {ι : Type*}

/-- A block of the relative derivative equation. -/
theorem sylvester_block (x y a v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : x*v+v*y=x*a) : v=(x/(x+y))*a := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

theorem logistic_block (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x/(x+y)=1/(1+y/x) := by
  field_simp

theorem vector_comparison (j a b z : ℝ) (hj : 0 ≤ j) (hz : 0 ≤ z)
    (ha : 7*j/8-z/8 ≤ a) (hb : b ≤ 9*j/8+z/8) :
    b ≤ 2*a+z := by
  linarith

theorem coherent_cost (a b z : ℝ) (hb : 0 ≤ b)
    (h : b ≤ 2*a+z) :
    (z^2+b^2)/8 - 2*z^2 ≤ a^2 := by
  linarith only [mul_self_le_mul_self hb h, sq_nonneg (2*a-z), sq_nonneg z]

theorem weighted_coherent (s : Finset ι) (p x d v : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hh : ∀ i ∈ s, x i/8-2*v i ≤ d i) :
    (∑ i ∈ s, p i*x i)/8-2*(∑ i ∈ s, p i*v i) ≤ ∑ i ∈ s, p i*d i := by
  rw [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (hh i hi) (hp i hi)]

theorem floor_cost (B n d e lost : ℝ) (hB : 0 < B) (hn : 0 ≤ n)
    (hd : d=256*B) (he : e ≤ 1/128)
    (h : lost ≤ n*(e+4*B/d)) :
    n/16 ≤ n/8-2*lost := by
  rw [hd] at h
  have hx : 4*B/(256*B)=1/64 := by field_simp; ring
  rw [hx] at h
  linarith only [mul_le_mul_of_nonneg_left he hn,h,hn]

theorem scaled_derivative (M s c : ℝ) (hM : 0 < M)
    (hc : 0 < c) :
    c/(M*c/s)=s/M := by field_simp; ring

theorem extraction_contrast (n x y e : ℝ)
    (hx : n/16 ≤ x) (hy : y/8 ≤ 3*e)
    (he : 1024*e ≤ n) (hn : 0 ≤ n) :
    n/32 ≤ x-y := by linarith

theorem error_control (n m p : ℝ) (hn : 0 < n)
    (hm : m ≤ n/2) (hp : n/2 < p) :
    m/n < p/n := div_lt_div_of_pos_right (lt_of_le_of_lt hm hp) hn

theorem double_relative (a b c : ℝ) :
    a*(b-c) - (a-b)*c = a*b-2*a*c+b*c := by ring

/-- Off-diagonal entries for a ratio u of neighboring weights. -/
theorem antisymmetric (a t u : ℝ)
    (ha : a ≠ 0) (hw : u-1/u ≠ 0) :
    (-t/(a*(u-1/u)))*u - (-t/(a*(u-1/u)))/u = -t/a := by
  rw [div_eq_mul_inv (-t/(a*(u-1/u))) u, ← mul_sub, ← one_div]
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero ha hw) ha]
  ring

theorem harmonic_ratio (u : ℝ) (hu : u ≠ 0) (hv : u+1 ≠ 0)
    (hw : u-1/u ≠ 0) :
    (u+1/u-2)/(u-1/u)=(u-1)/(u+1) := by
  rw [div_eq_div_iff hw hv]
  field_simp
  ring

theorem ground_edge (a x y u : ℝ) (hu : u ≠ 0) :
    a*u*(x-y/u)^2 = a*u*x^2+a/u*y^2-2*a*x*y := by
  field_simp
  ring

theorem positive_edges (s : Finset ι) (w x y : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i*(x i-y i)^2 := by
  exact sum_nonneg fun i hi => mul_nonneg (h i hi) (sq_nonneg _)

theorem laplace_inverse (x y f : ℝ) :
    (f+(x-y)^2*f)/(1+(x-y)^2)=f := by
  rw [div_eq_iff (by positivity)]
  ring

theorem root_difference (x y : ℝ) : x*(x-y)+(x-y)*y=x^2-y^2 := by ring

theorem trace_gain (e v c t u : ℝ) (h1 : c ≤ v) (h2 : 2*t*e ≤ c)
    (h3 : v-t*e ≤ u) : c/2 ≤ u := by
  linarith

#print axioms sylvester_block
#print axioms logistic_block
#print axioms vector_comparison
#print axioms coherent_cost
#print axioms weighted_coherent
#print axioms floor_cost
#print axioms scaled_derivative
#print axioms extraction_contrast
#print axioms error_control
#print axioms double_relative
#print axioms antisymmetric
#print axioms harmonic_ratio
#print axioms ground_edge
#print axioms positive_edges
#print axioms laplace_inverse
#print axioms root_difference
#print axioms trace_gain

end WeightedCells
