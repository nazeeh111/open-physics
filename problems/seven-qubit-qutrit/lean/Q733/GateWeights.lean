import Q733.FourCopies
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar calculations for the order-three sectors. The hypotheses on
expectations express the weight supports and the detection equations. -/
namespace Q733.GateWeights
noncomputable section
open Finset
set_option maxHeartbeats 900000

theorem two_layers (u v p : ℝ) :
    p*u^2 + (1-p)*v^2 = (u+v)*(p*u + (1-p)*v) - u*v := by
  ring

theorem common_moments (x y : ℝ) (a : y = 3*x) (b : y = 5*x-4) :
    x = 2 ∧ y = 6 := by
  constructor <;> linarith

theorem four_sites (p q : ℝ) (hp : 3 * (1-p) = 2)
    (hq : q + 4*(1-q) = 2) :
    p + (1-p)/2 = 2/3 ∧ -q/2 - (1-q) = -(2/3) := by
  constructor <;> linarith

theorem four_exclusion (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 2^2 ≤ 6*b) (hc : 4*(2/9)^2 ≤ c)
    (h : 5*a+b+3*c ≤ 1) : False := by
  linarith

theorem five_exclusion (a b c : ℝ) (ha : 1 ≤ 5*a)
    (hb : 2^2 ≤ 10*b) (hc : 0 ≤ c)
    (h : 5*a+b+3*c ≤ 1) : False := by
  linarith

theorem doublet_indicator (u v s : ℝ) (h : s^2 = 9) :
    (1-(u+v)*s/3+u*v)/4 = ((1-s*u/3)/2)*((1-s*v/3)/2) := by
  linear_combination -u*v/36*h

theorem indicator_values (u s : ℝ) (h : u^2 = 1) (k : s^2 = 9) :
    (1-s*u/3)/2 = 0 ∨ (1-s*u/3)/2 = 1 := by
  have h1 : (s*u-3)*(s*u+3) = 0 := by
    linear_combination s^2*h + k
  rcases mul_eq_zero.mp h1 with a|a
  · left
    linarith
  · right
    linarith

theorem layer_masses (x y : ℝ) (h : x = y) (k : x+y = 1) :
    2*x+5*y = 7/2 ∧ 4*x+25*y = 29/2 := by
  constructor <;> linarith

theorem singleton (p q r : ℝ) (s : p+q+r = 1)
    (u : 3*q+6*r = 7/2) (v : 9*q+36*r = 29/2) :
    p = 1/18 ∧ q = 13/18 ∧ r = 2/9 := by
  constructor
  · linarith
  constructor <;> linarith

theorem layer_quadratic (w : ℝ) :
    (w - 3) * (w - 6) / 18 = (w^2 - 9*w + 18) / 18 := by ring

theorem trace_gate (a b c : ℝ) (h : a = b) (k : a = c) :
    3*a - (a+b+c) = 0 := by linarith

end
end Q733.GateWeights
