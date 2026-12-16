import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local group, Fourier and scalar identities for the proof using three
replicas. The analytic estimates, existence of gauges and measure
comparisons are outside this formalization. -/
namespace ReplicaBridges

variable {G : Type*} [Group G]

/-- The time link in the original predictable frames is known
before the new time variable is drawn. -/
theorem time_log_argument (u v h b : G) :
    (u*h)*b*(v*(h*b))⁻¹ = u*v⁻¹ := by
  group

/-- Independence from the current outgoing time link gives
a fixed left multiplication in the substitution. -/
theorem time_substitution (r u v h b : G) :
    r⁻¹*u*(v*(h*b)) = (r⁻¹*u*v*h)*b := by
  group

/-- Reading a permuted component at the terminal time. -/
theorem last_substitution (r s t b : G) :
    r⁻¹*(s*b*t⁻¹)*t = r⁻¹*s*b := by
  group

/-- The terminal relative gauge is recovered exactly. -/
theorem terminal_frame (r s t b : G) :
    r*(r⁻¹*s*b)*t⁻¹ = s*b*t⁻¹ := by
  group

/-- Formula for the difference of two consecutive sums under
a shift of their common interval. -/
theorem shifted_sum (incoming outgoing middle : ℝ) :
    (incoming+middle)-(middle+outgoing) = incoming-outgoing := by
  ring

/-- The longitudinal error for one frequency shell. -/
theorem longitudinal (p x u y : ℝ) :
    x - (1-p)*(y-u) = p*x + (1-p)*u + (1-p)*(x-y) := by
  ring

/-- The Hodge identity on ordinary real frequency symbols.
The complex symbol is treated by the adjoint identity in the paper. -/
theorem exterior_norm (u v w x y z : ℝ) :
    (u*y-v*x)^2 + (u*z-w*x)^2 + (v*z-w*y)^2 =
      (u^2+v^2+w^2)*(x^2+y^2+z^2) - (u*x+v*y+w*z)^2 := by
  ring

/-- A conjugacy-invariant cyclic rotation preserves the quadratic cost. -/
theorem cyclic_norm (a b c x y z : ℝ) (hu : a^2+b^2+c^2=1)
    (hp : a*b+b*c+c*a=0) :
    (a*x+b*y+c*z)^2+(c*x+a*y+b*z)^2+(b*x+c*y+a*z)^2 =
      x^2+y^2+z^2 := by
  calc
    _ = (a^2+b^2+c^2)*(x^2+y^2+z^2) +
      2*(a*b+b*c+c*a)*(x*y+y*z+z*x) := by ring
    _ = _ := by rw [hu,hp]; ring

/-- The temporal linear field has one residual rotation increment,
including at the final time. -/
theorem kinetic (a b c u v : ℝ) :
    v*b-u*a+v*c = v*(b-a+c)+(v-u)*a := by ring

/-- Opposite rotations remove the antisymmetric part of the cross term. -/
theorem signed_average (l m h : ℝ) :
    ((l+m+h)^2 + (l+m-h)^2)/2-l^2 = 2*l*m+m^2+h^2 := by
  ring

/-- Difference between exact and linearized quadratic actions. -/
theorem action_remainder (x y : ℝ) :
    (x+y)^2 - x^2 = 2*x*y + y^2 := by
  ring

/-- The two cyclic permutations give the same product at repeated endpoints. -/
theorem permutations (b c d : ℝ) : b*c*d = b*d*c := by
  ring

/-- Extract a cross ratio by cancelling the third strictly positive factor. -/
theorem cancel_third {a b c d R : ℝ} (hd : 0 < d)
    (h : a*d*d ≤ R*(b*c*d)) : a*d ≤ R*(b*c) := by
  apply le_of_mul_le_mul_right _ hd
  simpa only [mul_assoc] using h

/-- The endpoint integration eliminates the second copy. -/
theorem marginal {k r u v p q : ℝ} (h : k*p ≤ r*(u*v))
    (hp : p = 1) (hq : q = u*v) : k ≤ r*q := by
  rw [hp,mul_one] at h
  rw [hq]
  exact h

/-- The signed image lower bound and restriction probability
produce the upper estimate for a full bridge. -/
theorem union_bound {m f n R z : ℝ} (h : m/2 ≤ f)
    (h' : f ≤ n*R*(z/2)) : m ≤ n*R*z := by
  linarith

/-- Set t=β^(1/4). The nonlinear accumulation is at the same
scale as the signed kinetic cost. -/
theorem action_scale {t n : ℝ} (h : 0 ≤ n) (hk : n ≤ t) :
    n^2 ≤ t^2 := by nlinarith [mul_nonneg h (sub_nonneg.mpr hk)]

/-- The leading time scale and spatial cut threshold. -/
theorem cut_scale (t : ℝ) :
    t^4*(t^20)^2*t^15*t = (t^20)^3 := by ring

#print axioms time_log_argument
#print axioms time_substitution
#print axioms last_substitution
#print axioms terminal_frame
#print axioms shifted_sum
#print axioms longitudinal
#print axioms exterior_norm
#print axioms cyclic_norm
#print axioms kinetic
#print axioms signed_average
#print axioms action_remainder
#print axioms permutations
#print axioms cancel_third
#print axioms marginal
#print axioms union_bound
#print axioms action_scale
#print axioms cut_scale

end ReplicaBridges
