import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic parts of "Uniform estimates for Wilson transfer bridges and
strip variances". Kernel hypotheses enter explicitly. No analytical or
probabilistic conclusion on the Wilson model is assumed as an axiom. -/
namespace BridgeBlock

variable {G : Type*} [Group G]

/-- Simultaneous gauge rotations compose in the stated order. -/
theorem gauge_product (u a b c d : G) :
    a * (c * u * d⁻¹) * b⁻¹ = (a*c) * u * (b*d)⁻¹ := by
  group

/-- The relative gauges reconstruct every column variable recursively. -/
theorem increment (a b c d : G) :
    a * (a⁻¹*b) * (b⁻¹*c) * (c⁻¹*d) = d := by
  group

/-- A common terminal change cancels on a consecutive spatial word. -/
theorem orbit_word (x y z w a b c d : G) :
    (a*x*b⁻¹)*(b*y*c⁻¹)*(c*z*d⁻¹)*(d*w*a⁻¹) =
        a*(x*y*z*w)*a⁻¹ := by
  group

/-- A tree-gauged plaquette with both side edges trivial. -/
theorem side_recover (u v : G) : (1*u*1⁻¹*v⁻¹)*v = u := by
  group

/-- The real interpolation bound in the weighted kinetic estimate. -/
theorem weight_split (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

/-- Elastic and kinetic powers at the terminating scale. -/
theorem action_balance (t d : ℝ) (h : t*d = 1) :
    t^4*d = t^3 ∧ t^2 = t^3*d := by
  constructor
  · linarith [congrArg (fun x : ℝ => t^3*x) h]
  · linarith [congrArg (fun x : ℝ => t^2*x) h]

/-- Exact exponent arithmetic for the three rows, denominator 24. -/
theorem killing_balance (t : ℝ) :
    t^8*t^16 = t^24 ∧ t^18*t^9 = t^27 ∧ t^18*t^6 = t^24 := by
  constructor
  · ring
  · constructor <;> ring

/-- The number of failure terms after two outer hit tests per stage. -/
theorem missed (f : ℕ → ℝ) (e : ℝ) (h₀ : f 0 ≤ e)
    (h : ∀ n, f (n+1) ≤ 2*f n + e) :
    ∀ n, f n ≤ (2^(n+1)-1)*e := by
  intro n
  induction n with
  | zero => simp only [Nat.zero_add, pow_one]
            linarith
  | succ n ih =>
    rw [pow_succ (2 : ℝ) (n+1)]
    linarith [h n]

/-- The two hits leave at least half the interval unconditioned. -/
theorem length_balance {n p i j : ℕ}
    (hn : 4*p ≤ n) (hi : i ≤ p) (hj : j ≤ p) :
    n ≤ 2*(n-i-j) := by
  omega

/-- Cancelling a common product of endpoint entrance masses by comparison
with the limiting kernel. -/
theorem first_hit {p q f c : ℝ} (hc : 0 ≤ c)
    (hp : p ≤ c*f) (hp' : f ≤ c*p)
    (hq : q ≤ c*f) (hq' : f ≤ c*q) :
    p ≤ c^2*q ∧ q ≤ c^2*p := by
  constructor
  · calc
      p ≤ c*f := hp
      _ ≤ c*(c*q) := mul_le_mul_of_nonneg_left hq' hc
      _ = c^2*q := by ring
  · calc
      q ≤ c*f := hq
      _ ≤ c*(c*p) := mul_le_mul_of_nonneg_left hp' hc
      _ = c^2*p := by ring

/-- An event with both first hits carries at least half the bridge weight. -/
theorem first_hit_weight {p j l r : ℝ} (hl : 4*l ≤ p)
    (hr : 4*r ≤ p) (h : p-j ≤ l+r) : p ≤ 2*j := by
  linarith

/-- Bernoulli's inequality used in the extraction of the one-step gap. -/
theorem power_gap {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∀ n : ℕ, 1-r^n ≤ n*(1-r) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h : r^n ≤ 1 := pow_le_one₀ hr hr'
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr')]

theorem extract_gap {r α : ℝ} {n : ℕ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : r^n ≤ 1-α) : α ≤ n*(1-r) := by
  linarith [power_gap hr hr' n]

/-- The square of a splice difference after subtracting a common center. -/
theorem splice (a b m : ℝ) :
    (a-b)^2 ≤ 2*((a-m)^2+(b-m)^2) := by
  nlinarith [sq_nonneg (a+b-2*m)]

/-- Conditional average over two coordinates with a common exterior. -/
theorem conditional_jensen (a b t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1) :
    (t*a+(1-t)*b)^2 ≤ t*a^2+(1-t)*b^2 := by
  nlinarith [mul_nonneg (mul_nonneg h (sub_nonneg.mpr h')) (sq_nonneg (a-b))]

/-- The score penalty at a spatial coordinate incident with two bonds. -/
theorem score_square (a b c : ℝ) :
    (a+b+c)^2 ≤ 2*a^2 + 4*(b^2+c^2) := by
  nlinarith [sq_nonneg (a-b-c), sq_nonneg (b-c)]

/-- Combining the vertical and horizontal estimates before absorbing
the polynomial and exponential constants. -/
theorem spatial_reduction {total vertical averaged full energy k C A : ℝ}
    (hk' : k ≤ 1) (hv : 0 ≤ vertical) (hA : 0 ≤ A)
    (ht : total = vertical + averaged) (hp : k*averaged ≤ full)
    (hg : full ≤ 2*energy+A*vertical) (hc : vertical ≤ C*energy) :
    k*total ≤ (2+(1+A)*C)*energy := by
  have h₁ := mul_le_mul_of_nonneg_right hk' hv
  have h₂ := mul_le_mul_of_nonneg_left hc hA
  rw [ht]
  linarith

#print axioms gauge_product
#print axioms increment
#print axioms orbit_word
#print axioms side_recover
#print axioms weight_split
#print axioms action_balance
#print axioms killing_balance
#print axioms missed
#print axioms length_balance
#print axioms first_hit
#print axioms first_hit_weight
#print axioms power_gap
#print axioms extract_gap
#print axioms splice
#print axioms conditional_jensen
#print axioms score_square
#print axioms spatial_reduction

end BridgeBlock
