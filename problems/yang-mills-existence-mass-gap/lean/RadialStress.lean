import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar parts of "Spatial measurements of the spin-two stress spectrum
at a fixed Euclidean time separation". The spectral representation, the
translation law and the analytic estimates are outside this file.
-/

namespace RadialStress

/-- Coefficient of q qᵗ in the projected shell matrix square. -/
theorem square_coeff (s u v d : ℝ) (hd : d = -s) :
    s^2 * u + (2*s + d)*v = s*(s*u+v) := by rw [hd]; ring

theorem trace_coeff (s d : ℝ) (hd : d = -s) : 4*s + d = 3*s := by linarith

/-- The scalar and traceless contractions with s² already cleared.
Here a denotes a matrix entry, b the matching entry of the square. -/
theorem projection (s a b t : ℝ) (hb : b = s*a) (ht : t = 3*s) :
    b/3 - (a*t/3)/3 = 0 ∧
    (a*t+b)/2 - b/3 = 5*s*a/3 ∧
    b - a*t/3 = 0 := by
  rw [hb, ht]
  constructor
  · ring
  constructor <;> ring

theorem vacuum_removal (x y z : ℝ) (h : x = y) :
    (x-z/3) - (y-z/3) = 0 := by linarith

theorem shell_factor (s x y z : ℝ) :
    ((s+x)+(s+y)+(s+z))/3 - (s-(s+x+y+z))
      = s + 4*(x+y+z)/3 := by ring

theorem minkowski_gap (E p m s : ℝ) (hs : E^2-p^2 = s) (hm : m^2 ≤ s) :
    m^2 ≤ (E-p)*(E+p) := by linarith

/-- Combining the factors that arise in the two Laplace transforms. -/
theorem ode (s a b : ℝ) (h : -s*a + (4/3 : ℝ)*(3/2)*b = 0) :
    s*a = 2*b := by linarith

theorem maxwell_normalization :
    (5 : ℝ)/3 * (16*24) / 80 = 8 := by norm_num

theorem fifth_weight (v u c η : ℝ) (hv : 0 ≤ v)
    (hu : u ≤ η*v^5) (he : 5*η ≤ c/2) :
    5*u-c*v^5 ≤ -c*v^5/2 := by
  linarith only [hu, mul_le_mul_of_nonneg_right he (pow_nonneg hv 5)]

theorem log_recurrence (x b : ℝ) :
    (5*x+b)+b/4 = 5*(x+b/4) := by ring

theorem sparse_iteration (x : ℕ → ℝ) (b : ℝ)
    (step : ∀ j, x (j+1) ≤ 5*x j+b) (j : ℕ) :
    x j+b/4 ≤ (5:ℝ)^j*(x 0+b/4) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    linarith only [step j, ih]

theorem spectral_witness (A B G L c : ℝ)
    (hB : c ≤ B) (h : B ≤ A*G+L) (hL : L ≤ c/2) :
    c/2 ≤ A*G := by linarith

/-- One compensated atom covers a whole cluster. -/
theorem compensation (h z : ℝ) (h0 : 0 < h) (hz : h⁻¹ ≤ z) :
    1 ≤ h*z := by
  have hi := mul_le_mul_of_nonneg_left hz h0.le
  rwa [mul_inv_cancel₀ h0.ne'] at hi

theorem first_spike_loss (a x C : ℝ) (h : 2*a ≤ C*x) :
    a-C*x ≤ -(C*x)/2 := by linarith

theorem later_spike_loss (a x : ℝ) (h : a ≤ 2*x) :
    a-4*x ≤ -2*x := by linarith

theorem bessel_recurrence (a z i j p q : ℝ)
    (hp : p = 3*i+z*j) (hq : q = 4*p+z*i) :
    60*i - 80*a*p + 16*a^2*q =
      (60-240*a+192*a^2+16*a^2*z)*i + (64*a^2-80*a)*z*j := by
  rw [hq, hp]
  ring

theorem lower_remainder (a z i j : ℝ) :
    (60-240*a+192*a^2+16*a^2*z)*i + (64*a^2-80*a)*z*j -
      (60-240*a+192*a^2+(48*a^2-40*a)*z)*i =
      8*a*(5-4*a)*z*(i-2*j) := by ring

theorem radial_coefficients (a : ℝ) (ha : 16/17 ≤ a) :
    0 < 60-240*a+192*a^2 ∧ 0 < 48*a^2-40*a := by
  have hp : 0 ≤ (a-16/17)^2 := sq_nonneg _
  constructor <;> linarith

theorem null_sign_change :
    60 - 240*(9/10 : ℝ) + 192*(9/10 : ℝ)^2 < 0 := by norm_num

theorem positive_weight (x y z : ℝ)
    (h : y < (4*x+z)/5) : 0 < x-5*y/4+z/4 := by linarith

theorem dilation_moments (x y : ℝ) :
    (x+y) - 5*(x+4*y)/4 + (x+16*y)/4 = 0 := by ring

theorem quadratic_moment :
    (1 : ℝ) - 5*4^2/4 + 16^2/4 = 45 := by norm_num

#print axioms square_coeff
#print axioms trace_coeff
#print axioms projection
#print axioms vacuum_removal
#print axioms shell_factor
#print axioms minkowski_gap
#print axioms ode
#print axioms maxwell_normalization
#print axioms fifth_weight
#print axioms log_recurrence
#print axioms sparse_iteration
#print axioms spectral_witness
#print axioms compensation
#print axioms first_spike_loss
#print axioms later_spike_loss
#print axioms bessel_recurrence
#print axioms lower_remainder
#print axioms radial_coefficients
#print axioms null_sign_change
#print axioms positive_weight
#print axioms dilation_moments
#print axioms quadratic_moment

end RadialStress
