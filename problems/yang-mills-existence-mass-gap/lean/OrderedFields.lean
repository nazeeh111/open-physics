import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar estimates in Ordered fields and the set of gapped vacuum phases.
In particular the two regimes of the heat comparison retain an explicit
power of the logarithm. The field construction and the physical
threshold are outside these scalar statements.
-/
noncomputable section
namespace OrderedFields

/-- A cut below b removes each padding at cost at most exp 1. -/
theorem remove_padding {b E F : ℝ} (hb : 0 < b) (hE : E ≤ b) (hF : F ≤ b) :
    Real.exp (E/(1+b)) * Real.exp (F/(1+b)) ≤ Real.exp 2 := by
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
  exact (div_le_iff₀ (by positivity : 0 < 1+b)).mpr (by linarith)

/-- The first energy gap is counted once in the hot vector and each
intermediate gap once. The vacuum has energy zero. -/
theorem hot_profile (r h E F : ℝ) :
    Real.exp (-(h-r)*E) * Real.exp (-r*(E+F)) *
      Real.exp (-(h-2*r)*F) * Real.exp (-r*F) =
    Real.exp (-h*E) * Real.exp (-h*F) := by
  simp only [← Real.exp_add]
  congr 1
  ring

/-- Scalar comparison in the Schur estimate. -/
theorem band_ratio {m n : ℝ} (hn : 0 ≤ n) :
    (1+m+n)/(1+n) ≤ 2*(1+|m-n|) := by
  apply (div_le_iff₀ (by positivity : 0 < 1+n)).mpr
  nlinarith only [le_abs_self (m-n), abs_nonneg (m-n),
    mul_nonneg hn (abs_nonneg (m-n))]

/-- Exterior-product estimate used on the positive matrix measure.
Apply separately to the real and imaginary parts of each vector. -/
theorem curl_contraction (x y z A B C : ℝ) :
    (x*B-y*A)^2 + (x*C-z*A)^2 + (y*C-z*B)^2 ≤
      (x^2+y^2+z^2)*(A^2+B^2+C^2) := by
  nlinarith only [sq_nonneg (x*A+y*B+z*C)]

/-- An elementary upper bound for a polynomial against the weight
exp(-y/2). -/
theorem power_weight {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    y^k ≤ (2*(k:ℝ))^k * Real.exp (y/2) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu : y/(2*(k:ℝ)) ≤ Real.exp (y/(2*(k:ℝ))) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h := pow_le_pow_left₀ (by positivity) hu k
  rw [div_pow, ← Real.exp_nat_mul, show (k:ℝ)*(y/(2*(k:ℝ))) = y/2 by
    field_simp
    ring] at h
  exact (div_le_iff₀ (by positivity)).mp h |>.trans_eq (mul_comm _ _)

/-- At y=(E/a)^(1/(n+1)) below L the scale a can be larger
than 1/(u L^(n+1)) by an entire factor of L. -/
theorem inner_heat {u L a y E : ℝ} (n : ℕ)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hy : 0 ≤ y) (hl : y ≤ L)
    (hr : 4*u*a*L^n ≤ 1) (he : E = a*y^(n+1)) :
    E^2 * Real.exp (-y) ≤
      a^2 * (2*((2*(n+1):ℕ):ℝ))^(2*(n+1)) * Real.exp (-2*u*E) := by
  have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hl n)
    (show 0 ≤ 4*u*a by positivity)).trans hr
  have h2 : 4*u*E ≤ y := by
    rw [he, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h1 hy]
  have hp := power_weight hy (show 0 < 2*(n+1) by positivity)
  calc
    _ = a^2 * y^(2*(n+1)) * Real.exp (-y) := by
      rw [he, mul_pow, ← pow_mul, Nat.mul_comm (n+1) 2]
    _ ≤ a^2 * ((2*((2*(n+1):ℕ):ℝ))^(2*(n+1)) * Real.exp (y/2)) *
         Real.exp (-y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h2]))
        (by positivity)

/-- On the complementary region, y >= L and z=(E/b)^(1/q) ≤ y. -/
theorem outer_heat {y z L : ℝ} (hl : L ≤ y) (hz : z ≤ y) :
    Real.exp (-y) ≤ Real.exp (-L/2) * Real.exp (-z/2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The integrated heat comparison has weight eight for J and
weight ten for its spatial curl. -/
theorem heat_floor {c a C G tail : ℝ} (ha : 0 < a)
    (hl : c*a^10 ≤ 3*C*a^2*G + tail)
    (ht : tail ≤ c*a^10/2) :
    c*a^8 ≤ 6*C*G := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith only [hl,ht]

#print axioms remove_padding
#print axioms hot_profile
#print axioms band_ratio
#print axioms curl_contraction
#print axioms power_weight
#print axioms inner_heat
#print axioms outer_heat
#print axioms heat_floor
end OrderedFields
