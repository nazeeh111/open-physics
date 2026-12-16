import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite implications in A variational formula for the residual entropy
of Wilson transfer matrices. All integrability, spectral and trajectory
requirements stay in the mathematical statements of the paper.
-/

namespace VariationalWilson

/-- The crossed estimate in Lemma 3.1 at fixed local data, after averaging
over a conditional distribution which can depend on the root value. The
disintegration is allowed to put weight on different parameter values
for different roots. The reference weights are absorbed in R and P. -/
theorem conditional_envelope {X U : Type} [Fintype X] [Fintype U]
    (R P q : X → U → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hR : ∀ x u, 0 ≤ R x u) (hP : ∀ x u, 0 ≤ P x u)
    (hq : ∀ x u, 0 ≤ q x u) (hn : ∀ x, ∑ u, q x u = 1)
    (hm : ∀ u, ∑ y, P y u ≤ 1)
    (cross : ∀ x u y v, R x u * R y v ≤ c^2 * P y u * P x v) :
    ∑ x, ∑ u, q x u * R x u ≤ c := by
  let r := fun x => ∑ u, q x u * R x u
  let p := fun x y => ∑ u, q x u * P y u
  have hr (x) : 0 ≤ r x :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hq x u) (hR x u)
  have hp (x y) : 0 ≤ p x y :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hq x u) (hP y u)
  have htotal (x) : ∑ y, p x y ≤ 1 := by
    unfold p
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ u, q x u := by
        apply Finset.sum_le_sum
        intro u _
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (hq x u) (hm u)
      _ = 1 := hn x
  have hcross (x y) : r x * r y ≤ c^2 * p x y * p y x := by
    unfold r p
    rw [mul_assoc (c^2)]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    linarith only [mul_le_mul_of_nonneg_left (cross x u y v)
      (mul_nonneg (hq x u) (hq y v))]
  have pair (x y) : 2 * (r x * r y) ≤ c * (r x * p x y + r y * p y x) := by
    have hh := mul_le_mul_of_nonneg_left (hcross x y) (mul_nonneg (hr x) (hr y))
    have hs : (2 * (r x * r y))^2 ≤ (c * (r x * p x y + r y * p y x))^2 := by
      nlinarith only [hh, sq_nonneg (c * (r x * p x y - r y * p y x))]
    have hu := mul_nonneg hc (add_nonneg (mul_nonneg (hr x) (hp x y))
      (mul_nonneg (hr y) (hp y x)))
    nlinarith only [hs, hu]
  have one : ∑ x, ∑ y, r x * p x y ≤ ∑ x, r x :=
    Finset.sum_le_sum fun x _ => by
      rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hr x) (htotal x)
  have two : ∑ x, ∑ y, r y * p y x ≤ ∑ x, r x := by
    rw [Finset.sum_comm]; exact one
  have both : ∑ x, ∑ y, 2 * (r x * r y) ≤
      ∑ x, ∑ y, c * (r x * p x y + r y * p y x) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pair x y
  simp_rw [← Finset.mul_sum] at both
  rw [← Finset.sum_mul] at both
  simp_rw [Finset.sum_add_distrib] at both
  have hh := both.trans (mul_le_mul_of_nonneg_left (add_le_add one two) hc)
  change ∑ x, r x ≤ c
  by_contra! hbad
  nlinarith only [hh, hc, hbad]

/-- Mixing the good-coordinate predictors with a strictly positive
reference keeps the description charge single, even for many roots. -/
theorem color (J L M D E R U T m a b p q t : ℝ)
    (h0 : J ≤ E + U)
    (h1 : E ≤ p + L*a)
    (h2 : U ≤ q + R + T)
    (h3 : p + q ≤ D + M)
    (h4 : T ≤ -b + m + a*t) :
    J + b ≤ D + M + R + (L+t)*a + m := by
  linarith only [h0, h1, h2, h3, h4]

/-- Absorb the detour term after moving between the two subdivisions. -/
theorem subdivisions (A C q L : ℝ) (ha : 0 ≤ A)
    (hc : C*q ≤ 1/2) (h : A ≤ C*(L+q*A)) :
    A ≤ 2*C*L := by
  linarith only [h, mul_le_mul_of_nonneg_right hc ha]

/-- The row power uses all four full tile directions and the uniform
shift on the time grid. -/
theorem tile_fraction (a m n P L H φ cost : ℝ)
    (hm : 0 < m) (hp : 0 < P) (hl : 0 < L)
    (h : m*n^4*(a/P)*L^3*H ≤ m*P^3*φ + cost) :
    (n*L/P)^4*(a/L)*H ≤ φ + cost/(m*P^3) := by
  have h0 : (n*L/P)^4*(a/L)*H * (m*P^3) = m*n^4*(a/P)*L^3*H := by
    field_simp
    ring
  have h1 : (φ + cost/(m*P^3))*(m*P^3) = m*P^3*φ + cost := by
    field_simp
    ring
  exact le_of_mul_le_mul_right (by rw [h0, h1]; exact h) (by positivity)

theorem redundancy (pair common whole larger floor : ℝ)
    (h1 : floor ≤ common) (h2 : floor ≤ whole)
    (h3 : common ≤ pair + larger - whole) :
    2*floor-larger ≤ pair := by linarith only [h1,h2,h3]

end VariationalWilson

#print axioms VariationalWilson.conditional_envelope
#print axioms VariationalWilson.color
#print axioms VariationalWilson.subdivisions
#print axioms VariationalWilson.tile_fraction
#print axioms VariationalWilson.redundancy
