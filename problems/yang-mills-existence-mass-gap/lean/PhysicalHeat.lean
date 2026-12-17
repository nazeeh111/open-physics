import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite steps in "Wilson transfer energies and diffusion on time slabs".
These lemmas concern the divergence algebra, the geometric taper
at arbitrary length and the scalar coefficients in the comparisons.
The path laws, PDE estimates and scaling limits are analytic inputs.
-/

namespace PhysicalHeat

/-- Mixed derivative of a weighted adjoint on a different slice. -/
theorem adjoint_commutator {A : Type*} [CommRing A]
    (X Y : A →+ A)
    (product : ∀ a b, Y (a*b) = Y a*b + a*Y b)
    (commute : ∀ u, Y (X u) = X (Y u)) (f V : A) :
    Y (-X f + X V * f) =
      (-X (Y f) + X V * Y f) + Y (X V) * f := by
  rw [map_add, map_neg, product, commute f]
  ring

/-- The neighbor-pair cost after extending to real tangent components. -/
theorem neighbor_budget (β x y : ℝ) (hb : 0 ≤ β) :
    -β * (x^2 + y^2) ≤ -2*β*x*y := by
  nlinarith [mul_nonneg hb (sq_nonneg (x-y))]

/-- Scalar division at the resolvent test, also if the pairing is zero. -/
theorem residual_bound (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a^2 ≤ b*a) : a ≤ b := by
  by_cases hz : a = 0
  · rw [hz]
    exact hb
  · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    by_contra hh
    have h1 : 0 < a-b := sub_pos.mpr (lt_of_not_ge hh)
    nlinarith [mul_pos hp h1]

/-- The geometric average plus the endpoint is a sum of increments. -/
theorem geometric_taper {A : Type*} [CommRing A]
    (ρ : A) (u : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.range n, (1-ρ)*ρ^j*u (j+1)) + ρ^n*u n =
        u 0 + ∑ j ∈ Finset.range n, ρ^j*(u (j+1)-u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    calc
      _ = ((∑ j ∈ Finset.range n, (1-ρ)*ρ^j*u (j+1)) + ρ^n*u n)
          + ρ^n*(u (n+1)-u n) := by ring
      _ = _ := by rw [ih]; ring

/-- The shifted increments have just one new endpoint. -/
theorem shifted_taper {A : Type*} [CommRing A]
    (r : A) (d : ℕ → A) (n : ℕ) :
    r * (∑ j ∈ Finset.range n, r^j*d (j+1)) + d 0 =
        (∑ j ∈ Finset.range n, r^j*d j) + r^n*d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    calc
      _ = (r * (∑ j ∈ Finset.range n, r^j*d (j+1)) + d 0) +
            r^n*r*d (n+1) := by ring
      _ = _ := by rw [ih]

/-- With orthogonal increments, the neighbor residual costs one quarter. -/
theorem neighbor_residual (a b c : ℝ) :
    b + (a+c+2*a)/4 - (a+b) = ((b-a)+(c-b))/4 := by ring

/-- Power cancellation used when deleting an alternating cell. -/
theorem deletion (t m z : ℝ) (k : ℕ) (ht : 0 < t)
    (hm : t^(k+1) ≤ m) (hz : z ≤ t^k) :
    t * z ≤ m := by
  calc
    _ ≤ t * t^k := mul_le_mul_of_nonneg_left hz ht.le
    _ = t^(k+1) := by rw [pow_succ, mul_comm]
    _ ≤ m := hm

/-- Gram identity for projection onto the two neighbors. -/
theorem transfer_predictor (z : ℝ) :
    1 - 4*z*(z/(1+z^2)) + 2*(1+z^2)*(z/(1+z^2))^2 =
      (1-z^2)/(1+z^2) := by
  have hp : 0 < 1+z^2 := by positivity
  field_simp
  ring

/-- The Poisson factor cancels the tangent slope. -/
theorem poisson_tangent (z u : ℝ)
    (hn : 1-2*z*u+z^2 ≠ 0) :
    ((1-z^2)/(1-2*z*u+z^2)) * (1 - 2*z*u/(1+z^2)) =
        (1-z^2)/(1+z^2) := by
  have hp : 0 < 1+z^2 := by positivity
  field_simp
  ring

/-- The rational perspective lies above the tangent, with exact surplus. -/
theorem reciprocal_tangent (x y a : ℝ) (hx : 0 < x)
    (hy : 0 < y) (ha : 0 ≤ a) :
    a/y - a/x + a*(y-x)/x^2 = a*(y-x)^2/(x^2*y) ∧
      0 ≤ a/y - a/x + a*(y-x)/x^2 := by
  have id : a/y - a/x + a*(y-x)/x^2 = a*(y-x)^2/(x^2*y) := by
    field_simp
    ring
  exact ⟨id, by rw [id]; positivity⟩

/-- The perspective split for the compressed resolvent. -/
theorem perspective_split (x q c : ℝ)
    (hn : x+(c-1)*q ≠ 0) :
    x*(x-q)/(x+(c-1)*q) =
      x-c*q + c*(c-1)*q^2/(x+(c-1)*q) := by
  field_simp
  ring

/-- Expansion of the conditional second moment before reversibility. -/
theorem weighted_pair (f pf pf₂ : ℝ) :
    (f-pf)^2 + (pf₂-pf^2)/2 =
      f*(f-pf) + (f-pf)^2/2 + (pf₂-f^2)/2 := by ring

/-- A finite bound for the first power difference times a long smoothing power. -/
theorem smoothing (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    ((n : ℝ)+1)*(1-x)*x^n ≤ 1 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]; linarith
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h2 := mul_le_mul_of_nonneg_right ih hx
    have h3 := mul_le_mul_of_nonneg_left (show x^(n+1) ≤ 1 from pow_le_one₀ hx hu)
      (sub_nonneg.mpr hu)
    rw [pow_succ] at h3
    nlinarith

/-- Momentum choices and the product of independent input labels. -/
theorem dimension_exponent (k r : ℕ) :
    3*k + (k+1)*(3*r) = 3*((k+1)*(r+1)-1) := by
  have ht : (k+1)*(r+1) = k*r + k + r + 1 := by ring
  rw [ht, Nat.add_sub_cancel]
  ring

/-- Recovering the squared mass bound from a fixed heat loss. -/
theorem mass_margin (a s k m p : ℝ) (hs : 0 < s) (hk : 0 < k)
    (h : a ≤ s*(k*m^2+p^2/k)) :
    a/(s*k)-p^2/k^2 ≤ m^2 := by
  apply sub_nonneg.mp
  have eq : m^2 - (a/(s*k)-p^2/k^2) =
      (s*(k*m^2+p^2/k) - a)/(s*k) := by
    field_simp
    ring
  rw [eq]
  exact div_nonneg (sub_nonneg.mpr h) (mul_pos hs hk).le

#print axioms adjoint_commutator
#print axioms neighbor_budget
#print axioms residual_bound
#print axioms geometric_taper
#print axioms shifted_taper
#print axioms neighbor_residual
#print axioms deletion
#print axioms transfer_predictor
#print axioms poisson_tangent
#print axioms reciprocal_tangent
#print axioms perspective_split
#print axioms weighted_pair
#print axioms smoothing
#print axioms dimension_exponent
#print axioms mass_margin

end PhysicalHeat
