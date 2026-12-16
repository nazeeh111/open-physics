import Mathlib.Algebra.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic parts of the gauge interpolation, compression and Hessian tests.
No claim here concerns differentiability, integration or a limiting measure.
-/

namespace SmoothGauge
open scoped BigOperators

section Interpolation
variable {I R : Type*} [Fintype I] [Ring R]

/-- Quadratic defect cancellation before projection onto the group.
Weights may be taken to be scalar multiples of the identity matrix. -/
theorem defect_mean (w f g : I → R) (x y : R) (hw : ∑ i, w i = 1)
    (hc : ∀ i, w i * x = x * w i) :
    (∑ i, w i * f i) * (∑ i, w i * g i) - ∑ i, w i * (f i * g i) =
    ((∑ i, w i * f i) - x) * ((∑ i, w i * g i) - y) -
      ∑ i, w i * ((f i - x) * (g i - y)) := by
  have h : ∀ i, w i * ((f i - x) * (g i - y)) =
      w i * (f i * g i) - w i * f i * y - x * (w i * g i) + w i * (x * y) := by
    intro i
    rw [← mul_assoc, mul_sub (w i), hc]
    calc
      _ = w i * (f i * g i) - w i * f i * y - x * (w i * g i) + (x * w i) * y := by
          noncomm_ring
      _ = _ := by rw [← hc, mul_assoc (w i) x y]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
  noncomm_ring

/-- The transport products entering the preceding cancellation. -/
theorem transport_defect (w : I → R) (a : I → I → R) (i j k : I)
    (hinv : ∀ l, a l j * a j l = 1) (hw : ∑ l, w l = 1)
    (hc : ∀ l, w l * a i j = a i j * w l) :
    (∑ l, w l * (a i l * a l j)) * (∑ l, w l * (a j l * a l k)) -
        ∑ l, w l * (a i l * a l k) =
    ((∑ l, w l * (a i l * a l j)) - a i j) *
      ((∑ l, w l * (a j l * a l k)) - a j k) -
       ∑ l, w l * ((a i l * a l j - a i j) * (a j l * a l k - a j k)) := by
  have e : ∀ l, (a i l * a l j) * (a j l * a l k) = a i l * a l k := by
    intro l
    rw [mul_assoc, ← mul_assoc (a l j), hinv, one_mul]
  simpa only [e] using defect_mean w (fun l => a i l * a l j)
    (fun l => a j l * a l k) (a i j) (a j k) hw hc

end Interpolation

section Compression
variable {R : Type*} [Ring R]

/-- Endomorphism identities. B is the inverse on the constrained space,
P the mean projection and S the bump lift extended by the projection. -/
theorem lifted_equation (B D P S : R) (hS : P * S = P) (hB : P * B = 0)
    (hD : D * B * D = D) :
    P * (S - B * D * S) = P ∧ D * (S - B * D * S) = 0 := by
  constructor
  · rw [mul_sub, hS, ← mul_assoc, ← mul_assoc, hB, zero_mul, zero_mul, sub_zero]
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, hD, sub_self]

/-- Differentiating D R = 0 and P R = P determines the variation of R. -/
theorem variation (B D P K dD dK : R) (hi : B * D = 1 - K * P)
    (h0 : P * dK = 0) (h1 : D * dK = -(dD * K)) :
    dK = -(B * dD * K) := by
  calc
    dK = (1 - K * P) * dK := by rw [sub_mul, one_mul, mul_assoc, h0, mul_zero, sub_zero]
    _ = _ := by rw [← hi, mul_assoc, h1, mul_neg, ← mul_assoc]

/-- A full period gives zero box mean when the rotation has no fixed vectors. -/
theorem rotating_mean (r x : R) (m : ℕ) (h : r ^ m = 1)
    (hfix : ∀ y : R, (r - 1) * y = 0 → y = 0) :
    ∑ i ∈ Finset.range m, r ^ i * x = 0 := by
  apply hfix
  rw [← Finset.sum_mul, ← mul_assoc, mul_geom_sum, h, sub_self, zero_mul]

end Compression

/-- The mixed term left by the curl and divergence in two directions. -/
theorem hodge_pair {E : Type*} [AddCommGroup E] (B : E → E → ℝ)
    (symm : ∀ x y, B x y = B y x)
    (add : ∀ x y z, B (x + y) z = B x z + B y z)
    (sub : ∀ x y z, B (x - y) z = B x z - B y z)
    (A C AT CT : E → E)
    (a : ∀ x y, B (AT x) y = B x (A y))
    (c : ∀ x y, B (C x) y = B x (CT y))
    (x y : E) :
    B (C x - A y) (C x - A y) + B (AT x + CT y) (AT x + CT y) =
      B (C x) (C x) + B (A y) (A y) + B (AT x) (AT x) + B (CT y) (CT y) +
      2 * B x (A (CT y) - CT (A y)) := by
  have ha : ∀ u v z, B z (u+v) = B z u + B z v := by
    intro u v z
    rw [symm, add, symm u z, symm v z]
  have hs : ∀ u v z, B z (u-v) = B z u - B z v := by
    intro u v z
    rw [symm, sub, symm u z, symm v z]
  simp only [add, sub, ha, hs]
  rw [symm (A y) (C x), symm (CT y) (AT x), a x (CT y), c x (A y)]
  ring

/-- The fourth-order homogeneous term in the constant-link obstruction,
with the mixed quadratic coefficient explicitly separated. -/
theorem wilson_quartic (a z C : ℝ) :
    C * ((a+z)*(a-z))^2 / 2 = C*a^4/2 - C*a^2*z^2 + C*z^4/2 := by
  ring

#print axioms defect_mean
#print axioms transport_defect
#print axioms lifted_equation
#print axioms variation
#print axioms rotating_mean
#print axioms hodge_pair
#print axioms wilson_quartic

end SmoothGauge
