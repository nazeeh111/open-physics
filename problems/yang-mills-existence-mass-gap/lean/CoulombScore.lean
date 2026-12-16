import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite algebra from Local estimates for smooth curvature tests in
four-dimensional Wilson theory. The analytic bounds, all gauge changes
and the probability comparison are proved separately in the article.
-/
namespace CoulombScore

/-- Splitting a heterogeneous exchange before using two dyadic schedules. -/
theorem split (x a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    x*a/(a+b)+x*b/(a+b) = x := by
  have hp : 0 < a+b := by positivity
  field_simp
  ring

/-- The two parts of a normalized exchange can be estimated independently. -/
theorem split_bound (x a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : x ≤ a+b) : x*a/(a+b) ≤ a ∧ x*b/(a+b) ≤ b := by
  have hp : 0 < a+b := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  · rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h hb.le]

/-- Exact gradient cancellation in one cell with two chosen coordinates. -/
theorem degree_zero (x xi xj xij : ℝ) :
    (xi-x)+(xij-xi)-(xij-xj)-(xj-x) = 0 := by ring

/-- The affine divergence does not constrain the original probe. -/
theorem affine (v t d e : ℝ) (hd : d=0) (he : e=v) :
    d+t*e=t*v := by rw [hd,he,zero_add]

/-- Composition of the two truncated inverse multipliers. -/
theorem multiplier (d g q : ℝ) (h : d*g=1-q) :
    d^2*g^2 = 1-(2*q-q^2) := by
  rw [← mul_pow,h]
  ring

/-- Euler identities for the cubic and quartic coefficient powers. -/
theorem euler (a x c w : ℝ) :
    (2*c*a*x)*a/2 = c*a^2*x ∧ (12*w*a^2*x)*a/3 = 4*w*a^3*x := by
  constructor <;> ring

/-- The score identity, after extracting the three homogeneity pairings.
The terms c and e represent the two different cubic derivatives. -/
theorem cancellation (v v' c e f q u w r : ℝ)
    (h : v' + (c-q) + (2*e-u)/2 + (3*f-w)/3 = v+r) :
    v'+c+e+f-v = q+u/2+w/3+r := by linarith

/-- If the last differential has order one or two, a chain
with at least two earlier coefficient powers gains two powers. -/
theorem trace_power (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ 2) :
    m+j-4 ≤ m-2 := by omega

/-- Column second norms require two fewer powers of kernel decay. -/
theorem column_power (m j : ℕ) (hj : j ≤ 2) : m+j-2 ≤ m := by omega

/-- An affine slice determinant equals its ambient determinant
in a basis with one tangent and one normal coordinate. -/
theorem determinant (t a b : ℝ) :
    (1+t*a)*1 - (t*b)*0 = 1+t*a := by ring

/-- Balance of the linear term and the frozen second variation. -/
theorem isotropic (b s β : ℝ) (hs : 0 < s) :
    β*(b/s)*s^4*(b/s^3)=β*b^2 ∧ β*(b/s)^2*s^2=β*b^2 := by
  constructor <;> field_simp
  ring

/-- Squared spatial and temporal half powers are encoded as r and l.
The time-thin probe has volume r^6 l^2 and gradient scale 1/l^2. -/
theorem anisotropic (b r l β : ℝ) (hr : 0 < r) (hl : 0 < l) :
    β*(b*l/r^3)*(r^6*l^2)*(b/(r^3*l^3))=β*b^2 ∧
    β*(b*l/r^3)^2*r^6/l^2=β*b^2 := by
  constructor <;> field_simp <;> ring

/-- Comparing the improved quartic residual to the isotropic target.
Here the scale called r in the article is t^2. -/
theorem quartic_ratio (b t S : ℝ) (hb : 0 < b) (ht : 0 < t)
    (hs : 0 < S) :
    (b^2*t^2*(b/t)/S) / (b/(t^2)^3) = b^2*t^7/S := by
  field_simp
  ring

/-- The largest power allowed by this pair of inequalities is strict. -/
theorem range (μ ν : ℝ) (hn : ν < 1/2) (h : 7*μ/2 ≤ 1+ν) :
    μ < 3/7 := by linarith

/-- Explicit available enclosing powers on both sides of the crossover. -/
theorem choose_small (μ : ℝ) (hp : 0 < μ) (h : μ < 1/3) :
    μ < 3*μ/2 ∧ 3*μ/2 < 1/2 ∧ 7*μ/2 ≤ 1+3*μ/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem choose_large (μ : ℝ) (hp : 1/3 ≤ μ) (h : μ < 3/7) :
    ∃ ν : ℝ, μ < ν ∧ ν < 1/2 ∧ ν ≤ 3*μ/2 ∧ 7*μ/2 ≤ 1+ν := by
  by_cases hu : 5*μ/2 ≤ 1
  · refine ⟨(μ+1/2)/2,?_,?_,?_,?_⟩ <;> linarith
  · refine ⟨(7*μ/2-1+1/2)/2,?_,?_,?_,?_⟩ <;> linarith

/-- The low derivative estimate uses ν ≤ 3μ/2. -/
theorem envelope (μ ν : ℝ) (h : ν ≤ 3*μ/2) :
    -(1/2)-2*μ ≤ -(1/2)-μ/2-ν := by linarith

/-- The joint comparison uses a common exponential price per cube. -/
theorem price (gain action jac cost : ℝ)
    (hg : action+jac+cost ≤ gain) : cost ≤ gain-action-jac := by linarith

#print axioms split
#print axioms split_bound
#print axioms degree_zero
#print axioms affine
#print axioms multiplier
#print axioms euler
#print axioms cancellation
#print axioms trace_power
#print axioms column_power
#print axioms determinant
#print axioms isotropic
#print axioms anisotropic
#print axioms quartic_ratio
#print axioms range
#print axioms choose_small
#print axioms choose_large
#print axioms envelope
#print axioms price
end CoulombScore
