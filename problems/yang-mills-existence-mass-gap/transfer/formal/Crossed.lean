import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Algebra used to extract and compare complementary Wilson correlations.
An integration error is retained for each differentiated cutoff. Bounds
on the errors, angular integrals and the Gibbs law are analytic inputs. -/

namespace YangMills.Crossed

variable {A : Type*} [CommRing A]

/-- One derivative, one linear curvature, its contraction and the score.
The ring can be a ring of smooth functions. -/
structure Step (A : Type*) [CommRing A] where
  D : A →+ A
  L : A
  d : A
  z : A
  prod (x y : A) : D (x*y) = D x * y + x * D y
  self : D L = d

namespace Step

variable (i j : Step A)

def centered := i.L * i.L - i.d

def op (f : A) := i.D f + i.z * f

def zeroOrder := i.z * i.z + i.D i.z

theorem twice (f : A) :
    i.op (i.op f) = i.zeroOrder * f + 2 * i.z * i.D f + i.D (i.D f) := by
  simp only [op, zeroOrder, map_add, i.prod]
  ring

/-- Keep all remainders, including the one from the first differentiation. -/
theorem eliminate {B : Type*} [AddCommGroup B] (E R : A →+ B)
    (h : ∀ f, E (i.L * f) = E (i.op f) + R f) (f : A) :
    E (i.centered * f) =
      E (i.op (i.op f)) + R (i.op f) + R (i.L * f) := by
  have e : i.op (i.L * f) = i.d * f + i.L * i.op f := by
    simp only [op, i.prod, i.self]
    ring
  rw [centered, sub_mul, mul_assoc, map_sub, h, e, map_add, h,
    add_assoc (E (i.d * f)), add_sub_cancel_left]

/-- The six terms of the iterated differential operator. -/
def terms :=
  i.zeroOrder * j.zeroOrder + 4 * i.z * j.z * i.D j.z +
  2 * i.z * i.D (j.D j.z) + 2 * (i.D j.z)^2 +
  2 * j.z * i.D (i.D j.z) + i.D (i.D (j.D j.z))

theorem six : i.op (i.op j.zeroOrder) = i.terms j := by
  rw [twice]
  simp only [terms, zeroOrder, map_add, i.prod]
  ring

/-- Two integrations for each of two squares. The opposite derivative
kills the first centered square. No commutation hypothesis is needed. -/
theorem pair {B : Type*} [AddCommGroup B] (E S R : A →+ B)
    (hi : ∀ f, E (i.L * f) = E (i.op f) + S f)
    (hj : ∀ f, E (j.L * f) = E (j.op f) + R f)
    (hz : j.D i.centered = 0) :
    E (j.centered * i.centered) =
       E (i.terms j) + S (i.op j.zeroOrder) + S (i.L * j.zeroOrder)
       + R (j.op i.centered) + R (j.L * i.centered) := by
  have e : j.op (j.op i.centered) = i.centered * j.zeroOrder := by
    rw [twice, hz, map_zero]
    ring
  rw [j.eliminate E R hj, e, i.eliminate E S hi, six]

end Step

/-- A minor of the two scalar arrays and a color variation. -/
def minor (a b u c d v e f w : A) :=
  (a*d-b*c)*w + (c*f-d*e)*u + (e*b-f*a)*v

/-- All four oriented triples on a mixed face. Variables u, v, w, z
are on positive links in lower, right, upper, left order. -/
theorem oriented (a b c d u v w z : A) :
    minor a 0 u 0 d v (-c) 0 (-w)
    + minor a 0 u 0 d v 0 (-b) (-z)
    + minor a 0 u (-c) 0 (-w) 0 (-b) (-z)
    + minor 0 d v (-c) 0 (-w) 0 (-b) (-z)
    = c*(b+d)*u + b*(a+c)*v - a*(b+d)*w - d*(a+c)*z := by
  unfold minor
  ring

/-- At a fixed radial direction the three contributions are the
degree-one energy, degree-three energy and the constant-field quartic.
The harmonic eigenvalues and spherical averages are separate inputs. -/
theorem angular (s x y q : ℝ) (hx : x = (18+8/9)*s)
    (hy : y = 16/9*s) (hq : q = (1-s)/6 + 5*s/24) :
    (x/4 + y/16)/8 - q/2 = (7*s-1)/12 := by
  rw [hx,hy,hq]
  ring

/-- The two rays have squared projection lengths 1 and 25, or 1 and 36.
The strict inequalities include an error allowance on the normalized
coefficient in units of the positive common factor. -/
theorem rays (x y : ℝ)
    (hx : |x - (28*1*25/(1+25)^2-1)| < 1/30)
    (hy : |y - (28*1*36/(1+36)^2-1)| < 1/30) :
    0 < x ∧ y < 0 := by
  rw [abs_lt] at hx hy
  constructor <;> linarith

theorem threshold (e m l ratio : ℝ) (hl : l > 0)
    (ht : 17318*l < 10000*(m-e)) (hr : ratio ≤ 1) :
    e - m + ratio*l < 0 := by
  linarith [mul_le_mul_of_nonneg_right hr hl.le]

#print axioms Step.twice
#print axioms Step.eliminate
#print axioms Step.six
#print axioms Step.pair
#print axioms oriented
#print axioms angular
#print axioms rays
#print axioms threshold

end YangMills.Crossed
