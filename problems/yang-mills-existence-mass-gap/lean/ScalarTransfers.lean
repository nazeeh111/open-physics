import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Optimization of the positive-energy leakage in the four-site scalar
comparison. A and B denote the squared mass and lower squared length.
The dispersion estimate and the unbounded-degree argument are analytic. -/
noncomputable section
namespace ScalarTransfers

theorem merge_cubes {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x^3 + y^3 < (x+y)^3 := by
  nlinarith [show 0 < 3*x*y*(x+y) by positivity]

theorem merge_inverse {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/(x+y) < 1/x+1/y := by
  have h : 1/(x+y) < 1/x := one_div_lt_one_div_of_lt hx (by linarith)
  exact h.trans (lt_add_of_pos_right _ (by positivity))

theorem pair {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    0 < x*(1-x) ∧ x*(1-x) ≤ 1/4 ∧
    x^3+(1-x)^3 = 1-3*(x*(1-x)) ∧
    1/x+1/(1-x) = 1/(x*(1-x)) := by
  have hy : 0 < 1-x := by linarith
  refine ⟨by positivity, ?_, by ring, ?_⟩
  · nlinarith [sq_nonneg (x-1/2)]
  · field_simp

theorem unequal {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    0 < 1/(3+Real.sqrt (9+3*B/A)) ∧ 1/(3+Real.sqrt (9+3*B/A)) < 1/6 := by
  have hr : 3 < Real.sqrt (9+3*B/A) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 9+3*B/A by positivity),
      Real.sqrt_nonneg (9+3*B/A), show 0 < 3*B/A by positivity]
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

theorem root {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    let u := 1/(3+Real.sqrt (9+3*B/A))
    3*B*u^2+6*A*u-A = 0 := by
  let r := Real.sqrt (9+3*B/A)
  have hp : 0 < 3+r := by unfold r; positivity
  have h : A*r^2 = 9*A+3*B := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  change 3*B*(1/(3+r))^2+6*A*(1/(3+r))-A = 0
  field_simp
  nlinarith

/-- Gap from the minimum after multiplying by positive denominators.
This also proves the optimizer unique in the fraction product. -/
theorem difference {A B u : ℝ} (h : 3*B*u^2+6*A*u-A = 0) (y : ℝ) :
    (B*y+A)*(3*u^2)-A*(y*(1-3*y)) = 3*A*(y-u)^2 := by
  nlinarith only [congrArg (fun r : ℝ => r*y) h]

theorem global_min {A B u y : ℝ} (ha : 0 < A) (hu : 0 < u)
    (h : 3*B*u^2+6*A*u-A = 0) (hy : 0 < y) (hy' : y ≤ 1/4) :
    A/(3*u^2) ≤ (B*y+A)/(y*(1-3*y)) := by
  have hd : 0 < 1-3*y := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [difference h y, show 0 ≤ 3*A*(y-u)^2 by positivity]

#print axioms merge_cubes
#print axioms merge_inverse
#print axioms pair
#print axioms unequal
#print axioms root
#print axioms difference
#print axioms global_min
end ScalarTransfers
