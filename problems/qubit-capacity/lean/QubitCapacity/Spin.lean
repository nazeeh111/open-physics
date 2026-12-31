import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Algebraic certificates for the spin restrictions

This module proves the feasibility threshold for the two-spin coefficient
matrix and the obstruction from the coupled-spin support line. It checks the
positive solution of the six moment equations at t = 17/25. Representations,
twirls and their relation to the channels are derived in the paper.
-/

noncomputable section
namespace QubitCapacity.Spin

def P (t : ℝ) := 31*t^4 - 22*t^3 + 29*t^2 - 28*t + 6
def p (t : ℝ) := (1+t)/2
def r (t : ℝ) := (1-t)/2
def a (t : ℝ) := (r t)^2
def c (t : ℝ) := 4/5 * (p t ^ 2 - r t ^ 2 - p t * r t)
def b (t : ℝ) := a t + c t / 2 - p t * r t
def route (t : ℝ) := 2/3 * p t * r t

theorem marginal (t : ℝ) :
    a t + 5/4 * c t + 3/2 * route t = p t ^ 2 ∧
    a t - b t + c t / 2 = p t * r t ∧
    a t = r t ^ 2 ∧ 3/2 * route t = p t * r t := by
  unfold b a c route
  constructor
  · ring
  constructor
  · ring
  exact ⟨rfl, by ring⟩

theorem determinant (t : ℝ) :
    a t * c t - b t ^ 2 = - P t / 100 := by
  unfold b a c p r P
  ring

theorem expand (x : ℝ) :
    P (2/3+x) = 31*x^4 + (182/3)*x^3 + (203/3)*x^2 + (488/27)*x - 14/81 := by
  unfold P
  ring

theorem monotone {x y : ℝ} (hx : 2/3 ≤ x) (hxy : x < y) : P x < P y := by
  let X := x-2/3
  let D := y-x
  have a0 : 0 ≤ X := sub_nonneg.mpr hx
  have b0 : 0 < D := sub_pos.mpr hxy
  rw [show P y = P (2/3+(X+D)) by unfold X D; ring_nf,
      show P x = P (2/3+X) by unfold X; ring_nf, expand, expand]
  apply sub_pos.mp
  ring_nf
  positivity

theorem endpoints :
    P (6759/10000) < 0 ∧ 0 < P (676/1000) ∧
    P (10127/15000) = -755563881986129/50625000000000000 := by
  norm_num [P]

theorem two_psd {t : ℝ} (ht : 2/3 ≤ t) (hu : t ≤ 1)
    (hP : P t ≤ 0) :
    0 ≤ route t ∧ ∀ x y : ℝ, 0 ≤ a t*x^2 + 2*b t*x*y + c t*y^2 := by
  have hp : 0 < p t := by unfold p; linarith
  have hr : 0 ≤ r t := by unfold r; linarith
  have hc : 0 < c t := by
    unfold c p r
    nlinarith [sq_nonneg t]
  refine ⟨by unfold route; positivity, ?_⟩
  intro x y
  apply nonneg_of_mul_nonneg_right _ hc
  rw [mul_comm (c t), show (a t*x^2 + 2*b t*x*y + c t*y^2)*c t =
      (b t*x+c t*y)^2 + (a t*c t - b t^2)*x^2 by ring, determinant]
  exact add_nonneg (sq_nonneg _) (mul_nonneg
    (div_nonneg (neg_nonneg.mpr hP) (by norm_num)) (sq_nonneg _))

theorem target :
    0 ≤ route (10127/15000) ∧ ∀ x y : ℝ,
    0 ≤ a (10127/15000)*x^2 + 2*b (10127/15000)*x*y + c (10127/15000)*y^2 := by
  apply two_psd <;> norm_num [P]

def y (t : ℝ) := 2*(t^2+4*t-1) / (3*(1+t^2))
def f (t : ℝ) := (5*t^2+2*t-1) / (3*(1+t^2))

theorem support_polynomial (t : ℝ) :
    (9*f t-1-4*y t)^2 - 20*y t*(1-y t) = 4*P t/(1+t^2)^2 := by
  have hd : 0 < 1+t^2 := by positivity
  unfold f y P
  field_simp
  ring

theorem support_necessary {t : ℝ} (ht : 2/3 ≤ t) (hy : 0 ≤ y t)
    (hu : y t ≤ 1)
    (h : f t ≤ (1+4*y t+2*√(5*y t*(1-y t)))/9) : P t ≤ 0 := by
  have hl : 0 < 9*f t-1-4*y t := by
    have hd : 0 < 1+t^2 := by positivity
    unfold f y
    field_simp
    nlinarith [sq_nonneg (t-2/3)]
  have hs : 9*f t-1-4*y t ≤ 2*√(5*y t*(1-y t)) := by linarith
  have hsq := pow_le_pow_left₀ hl.le hs 2
  have hnn : 0 ≤ 5*y t*(1-y t) := mul_nonneg (mul_nonneg (by norm_num) hy) (sub_nonneg.mpr hu)
  rw [mul_pow, Real.sq_sqrt hnn] at hsq
  have h0 : 4*P t/(1+t^2)^2 ≤ 0 := by
    rw [← support_polynomial]
    linarith
  have hd : 0 < (1+t^2)^2 := by positivity
  have := (div_le_iff₀ hd).mp h0
  linarith

/-- The six columns are computed in checks/symmetric.py by lowering the
highest vectors, averaging the two receiver marginals and taking the pole.
The coefficients below are their integer mixing numerators. -/
def weight : ℕ → ℚ
  | 0 => 35882773229905
  | 1 => 34928719748930
  | 2 => 588441128397
  | 3 => 77403830809774
  | 4 => 5515364306840
  | _ => 331369479279

def mix (u v w x y z : ℚ) :=
  (weight 0 * u/340 + weight 1 * v/116020 + weight 2 * w/24916 +
    weight 3 * x/316 + weight 4 * y/4216 + weight 5 * z/6) / 154650498703125

theorem positive_weights :
    0 < weight 0 ∧ 0 < weight 1 ∧ 0 < weight 2 ∧ 0 < weight 3 ∧
    0 < weight 4 ∧ 0 < weight 5 ∧
    weight 0 + weight 1 + weight 2 + weight 3 + weight 4 + weight 5 =
      154650498703125 := by norm_num [weight]

set_option maxHeartbeats 800000 in
theorem triple :
    mix 255 86895 8737 146 1961 1 = (21/25)^3 ∧
    mix 67 23287 8077 12 147 1 = (21/25)^2*(4/25) ∧
    mix 15 4971 8077 0 0 1 = (21/25)*(4/25)^2 ∧
    mix 3 867 25 0 0 1 = (4/25)^3 ∧
    mix 0 0 0 133 1747 1 = 2*(21/25)^2*(4/25) ∧
    mix 0 0 0 25 361 1 = 2*(21/25)*(4/25)^2 := by norm_num [mix, weight]

theorem block_partition (n : ℕ) (hn : 2 ≤ n) : ∃ a b : ℕ, n = 2*a + 3*b := by
  by_cases h : n%2=0
  · exact ⟨n/2,0,by omega⟩
  · exact ⟨(n-3)/2,1,by omega⟩

end QubitCapacity.Spin
