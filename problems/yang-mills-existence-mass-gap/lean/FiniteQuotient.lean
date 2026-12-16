import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic steps from "Wilson pressure after observing links modulo
a finite subgroup". No probability or geometric hypotheses are encoded
as axioms. In particular, the probability and spectral estimates in the
paper are not inferred merely from these identities. -/

namespace FiniteQuotient

variable {G : Type*} [Group G]

/-- Vertex gauges on a positive edge conjugate the extra lift label
by the terminal gauge, including for the two reversed edges. -/
theorem terminal_gauges (a b c d u v w z A B C D : G) :
    ((u*a*v⁻¹)*A) * ((v*b*w⁻¹)*B) *
    ((z*c*w⁻¹)*C)⁻¹ * ((u*d*z⁻¹)*D)⁻¹ =
    u*((a*(v⁻¹*A*v)) * (b*(w⁻¹*B*w)) *
    (c*(w⁻¹*C*w))⁻¹ * (d*(z⁻¹*D*z))⁻¹)*u⁻¹ := by
  group

/-- A label invisible to every terminal conjugation is central. -/
theorem orbit_test (x y r : G)
    (h : ∀ v : G, x*(v⁻¹*r*v)*y = x*r*y) :
    ∀ v : G, r*v = v*r := by
  intro v
  have hv := mul_left_cancel (mul_right_cancel (h v))
  calc
    r*v = v*(v⁻¹*r*v) := by group
    _ = v*r := by rw [hv]

/-- Logarithmic flat lift count on k copies minus the connected count. -/
theorem flat_discrepancy (k n a b : ℝ) :
    k*((n+3)*a-4*n*b)-((k*n+3)*a-4*(k*n)*b) =
      3*(k-1)*a := by
  ring

/-- The differences of conditional mean squares have the stated sign
in the derivative for a single real coordinate. -/
theorem record_derivative (m M c k : ℝ) :
    k*(m*m-m^2/2)-k*(M*m-M^2/2+c/2) =
       -(k/2)*(c-(m-M)^2) := by
  ring

/-- Bounds for the logarithm of one plus the activation. -/
theorem activation {a a' r e : ℝ} (hl : -(e*a+r) ≤ a'-a)
    (hu : a'-a ≤ e*a+r) :
    0 ≤ (1+e)*a+r-a' ∧ (1+e)*a+r-a' ≤ 2*e*a+2*r := by
  constructor <;> linarith

/-- Component label budget with a lower cost per occupied site. -/
theorem three_costs {m d t b x y z p : ℝ}
    (hm : m ≤ 5*d+t+b)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hx : 5*p ≤ x) (hy : p ≤ y) (hz : p ≤ z) :
    p*m ≤ x*d+y*t+z*b := by
  calc
    p*m ≤ p*(5*d+t+b) := mul_le_mul_of_nonneg_left hm hp
    _ = 5*p*d+p*t+p*b := by ring
    _ ≤ x*d+y*t+z*b := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hx hd)
        (mul_le_mul_of_nonneg_right hy ht)) (mul_le_mul_of_nonneg_right hz hb)

/-- Removing the common sum bounds the logarithmic discrepancy even
when large components have nonzero periods individually. -/
theorem common_sum {x y z a b : ℝ} (hx : z ≤ x) (hy : z ≤ y)
    (ha : x ≤ z+a) (hb : y ≤ z+b) : -b ≤ x-y ∧ x-y ≤ a := by
  constructor <;> linarith

/-- Conditional cross covariance from two symmetrized joint products. -/
theorem covariance_difference (x y p q k : ℝ)
    (h : y = (k-1)*p^2) :
    x-(k-1)*q^2 = x-y+(k-1)*(p^2-q^2) := by
  rw [h]
  ring

/-- Independent copies allow control by a sum of second moments. -/
theorem replica_products (x y z w : ℝ) :
    2*(x*y-z*w) ≤ x^2+y^2+z^2+w^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (z+w)]

/-- Failure and activation bound a product on their intersection. -/
theorem matching_risk {p a b : ℝ} (hp : 0 ≤ p) (ha : p ≤ a) (hb : p ≤ b) :
    p^2 ≤ a*b := by
  rw [pow_two]
  exact mul_le_mul ha hb hp (hp.trans ha)

#check terminal_gauges
#print axioms terminal_gauges
#print axioms orbit_test
#print axioms flat_discrepancy
#print axioms record_derivative
#print axioms activation
#print axioms three_costs
#print axioms common_sum
#print axioms covariance_difference
#print axioms replica_products
#print axioms matching_risk

end FiniteQuotient
