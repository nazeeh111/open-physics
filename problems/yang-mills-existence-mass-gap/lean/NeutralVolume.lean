import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic steps in the proof for the short-circle Hamiltonian.
These results cover the finite group operations and scalar reductions.
They do not formalize the analytic or probabilistic estimates. -/

namespace NeutralVolume

variable {G : Type*} [Group G]

/-- The two deck shifts computed on one lifted square agree. -/
theorem deck_square (a b c d : G) :
    (a⁻¹*b)*(b⁻¹*d) = (a⁻¹*c)*(c⁻¹*d) := by
  group

/-- The seam twist is the inverse of the frame transition. -/
theorem twisted_seam (h g u b : G) (eq : h = u*(g*b)) :
    h⁻¹*u*g = b⁻¹ := by
  rw [eq]
  group

/-- Hiding a gauge at a middle vertex leaves only the two ends. -/
theorem link_pair (a b c x y : G) :
    (a⁻¹*x*b)*(b⁻¹*y*c) = a⁻¹*(x*y)*c := by
  group

/-- Gauge transformation of one elementary plaquette. -/
theorem face (a b c d x y u v : G) :
    (a⁻¹*x*b)*(b⁻¹*y*c)*(d⁻¹*u*c)⁻¹*(a⁻¹*v*d)⁻¹ =
      a⁻¹*(x*y*u⁻¹*v⁻¹)*a := by
  group

/-- A mixed plaquette depends only on the two labels if they are central. -/
theorem mixed_center (a b x : G) (h : x*b=b*x) :
    a⁻¹*x*b*x⁻¹ = a⁻¹*b := by
  rw [mul_assoc a⁻¹ x b,h]
  group

/-- Flatness of a pair of commuting seam transitions. -/
theorem commuting_seams (a b : G) (h : a*b=b*a) :
    a*b*a⁻¹*b⁻¹ = 1 := by
  rw [h]
  group

/-- The plaquette difference is exact before taking coefficients modulo two. -/
theorem face_difference (a b c d : ℤ) :
    (b-a)+(c-b)+(d-c)+(a-d)=0 := by ring

/-- First crossing of the lower fraction threshold retains a large complement. -/
theorem greedy_balance {a b γ M : ℝ} (h : a < γ*M/2)
    (k : b ≤ (1-γ)*M) : a+b < (1-γ/2)*M := by
  linarith

/-- Translation averaging for a set of size a in a slice of size M. -/
theorem translation_bound {a M : ℝ} (ha : 0 ≤ a) (hk : 2*a ≤ M) :
    a*M ≤ 2*a*(M-a) := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hk)]

/-- Normalized union bound after extracting common mark types. -/
theorem witness_absorption {k c ℓ : ℝ} (hk : 0 ≤ k) (h : 2*ℓ ≤ c) :
    k*ℓ-k*c ≤ -(k*c)/2 := by
  linarith [mul_le_mul_of_nonneg_left h hk]

/-- Affine coefficient of a single kinetic term at a reduced trial. -/
theorem deletion_affine (x y δ : ℝ) :
    x+(1-δ)*y = δ*x+(1-δ)*(x+y) := by ring

/-- The concavity estimate for a fractional reserve of the link kinetic. -/
theorem deletion_reserve {e₀ e₁ et δ c : ℝ} (hp : 0 ≤ δ)
    (hu : e₁-e₀ ≤ c) (hc : δ*e₀+(1-δ)*e₁ ≤ et) :
    e₁-et ≤ δ*c := by
  linarith [mul_le_mul_of_nonneg_left hu hp]

/-- Completion of the two scalar squares in the heat estimates. -/
theorem heat_squares (x y : ℝ) :
    (-x^2/2+y*x ≤ y^2/2) ∧ (-y^2 ≤ x^2+2*y*x) := by
  constructor
  · nlinarith [sq_nonneg (x-y)]
  · nlinarith [sq_nonneg (x+y)]

/-- Hessian trace lower comparison when both endpoint errors are small. -/
theorem subtraction {x y e d c : ℝ} (h : d+c-e ≤ x) (k : y ≤ d+e) :
    c-2*e ≤ x-y := by linarith

/-- A harmonic bridge with high total mass cannot avoid every good patch. -/
theorem patch_fraction {total outside θ B : ℝ} (ht : (1-θ/4)*B ≤ total)
    (ho : outside ≤ (1-θ/2)*B) :
    θ*B/4 ≤ total-outside := by
  linarith

/-- Absorption of the contracting endpoint contribution. -/
theorem absorption {x y η ε : ℝ} (hx : 0 ≤ x) (he : 2*ε ≤ η)
    (h : (1-ε)*x ≤ (1-η)*x+y) : η*x ≤ 2*y := by
  linarith [mul_le_mul_of_nonneg_right he hx]

/-- The cross-term cancellation in a determinant of two real vectors. -/
theorem two_vector_determinant (a b c d : ℝ) :
    (a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 := by
  ring

/-- Restricting to common mass at least three quarters. -/
theorem determinant_floor {p q r : ℝ} (hp : 3/4 ≤ p) (hq : 3/4 ≤ q)
    (hr : r ≤ 1/16) : 1/2 ≤ p*q-r := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

/-- The two durations give the same normalized magnetic cost. -/
theorem fast_duration {t σ : ℝ} (h : t*σ=1) :
    t^4*(σ^2*σ + σ*σ^2) = 2*t := by
  calc
    _ = 2*t*(t*σ)^3 := by ring
    _ = _ := by rw [h]; ring

/-- The reference increment squared is at most one step variance. -/
theorem fast_steps {x m h : ℝ} (hn : 0 ≤ m) (hm : x^2 ≤ m*h) :
    x^2*m ≤ h*m^2 := by
  linarith [mul_le_mul_of_nonneg_right hm hn]

/-- The weighted frame error spends the uniform mass only once. -/
theorem frame_exception {n b r w : ℝ} (hr : 0 < r)
    (hb : b ≤ n*r) (hw : r*w ≤ r*n+b) : w ≤ 2*n := by
  apply le_of_mul_le_mul_left _ hr
  linarith

/-- The inverse singular-value loss is covered by the smaller error. -/
theorem quadratic_budget {a r u v : ℝ} (hr : 0 < r)
    (hu : u ≤ a*r) (hv : r*v ≤ a*r^2) : u+v ≤ 2*a*r := by
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_left hu hr.le]

#print axioms deck_square
#print axioms twisted_seam
#print axioms link_pair
#print axioms face
#print axioms mixed_center
#print axioms commuting_seams
#print axioms face_difference
#print axioms greedy_balance
#print axioms translation_bound
#print axioms witness_absorption
#print axioms deletion_affine
#print axioms deletion_reserve
#print axioms heat_squares
#print axioms subtraction
#print axioms patch_fraction
#print axioms absorption
#print axioms two_vector_determinant
#print axioms determinant_floor
#print axioms fast_duration
#print axioms fast_steps
#print axioms frame_exception
#print axioms quadratic_budget

end NeutralVolume
