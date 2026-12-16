import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The scalar step of the magnetic obstruction. The upper bound for the
ordinary doubled trace is reduced to three quadratic polynomials. We
give positive identities on the three regions instead of a floating
point minimization. No lattice hypotheses are hidden in this module.
-/
noncomputable section
namespace MagneticFloor

def upper (p q : ℝ) : ℝ := 1 - 2*p - 4*q
def twice (p q : ℝ) : ℝ := 1 - 4*p - 4*q
def hub (p q : ℝ) : ℝ := min (upper p q) (1 - 4*p + 4*q)
def spare (p q : ℝ) : ℝ := min (upper p q) ((1 + hub p q)/2 - 2*p)
def budget (p q : ℝ) : ℝ :=
  1 + hub p q ^ 2 + 2 * twice p q ^ 2 + 2 * upper p q ^ 2 +
    2 * spare p q ^ 2 + 128 * (p ^ 2 + q ^ 2)

/-- The exact Fourier budget on the polygon, including all its edges. -/
theorem polygon (p q : ℝ) (hq : 0 ≤ q) (hl : q ≤ p) (hp : p ≤ 1/6)
    (ht : 1/12 ≤ p+q) (hs : p+q ≤ 1/4) : budget p q ≤ 6 := by
  have h6 : 0 ≤ 1-6*p := by linarith
  have h7 : 0 ≤ 1-4*p-4*q := by linarith
  have h8 : 0 ≤ 12*(p+q)-1 := by linarith
  by_cases hx : 4*q ≤ p
  · have h1 : 0 ≤ p-4*q := by linarith
    have hw : hub p q = 1-4*p+4*q := by
      unfold hub upper
      exact min_eq_right (by linarith)
    have hj : spare p q = 1-4*p+2*q := by
      unfold spare upper
      rw [hw, min_eq_right (by linarith)]
      ring
    apply sub_nonneg.mp
    unfold budget
    rw [hw, hj]
    unfold twice upper
    have cert :
        (6 : ℝ) - (1+(1-4*p+4*q)^2+2*(1-4*p-4*q)^2+2*(1-2*p-4*q)^2+
          2*(1-4*p+2*q)^2+128*(p^2+q^2)) =
        40*q*q + 64*q*(p-4*q) + 40*q*(1-6*p) +
          12*(p-4*q)*(1-6*p) + 2*(1-6*p)*(12*(p+q)-1) := by ring
    rw [cert]
    positivity
  · have h2 : 0 ≤ 4*q-p := by linarith
    have hw : hub p q = upper p q := by
      unfold hub upper
      exact min_eq_left (by linarith)
    by_cases hy : 2*q ≤ p
    · have h3 : 0 ≤ p-2*q := by linarith
      have hj : spare p q = 1-3*p-2*q := by
        unfold spare
        rw [hw]
        unfold upper
        rw [min_eq_right (by linarith)]
        ring
      apply sub_nonneg.mp
      unfold budget
      rw [hw, hj]
      unfold upper twice
      have cert :
          (6 : ℝ) - (1+(1-2*p-4*q)^2+2*(1-4*p-4*q)^2+2*(1-2*p-4*q)^2+
            2*(1-3*p-2*q)^2+128*(p^2+q^2)) =
          32*(4*q-p)*(p-2*q) + 16*(4*q-p)*(1-6*p) + 10*(p-2*q)*(p-2*q) +
            20*(p-2*q)*(1-6*p) + 2*(1-6*p)*(12*(p+q)-1) := by ring
      rw [cert]
      positivity
    · have h4 : 0 ≤ 2*q-p := by linarith
      have h5 : 0 ≤ p-q := by linarith
      have hj : spare p q = upper p q := by
        unfold spare
        rw [hw]
        unfold upper
        exact min_eq_left (by linarith)
      apply sub_nonneg.mp
      unfold budget
      rw [hw, hj]
      unfold upper twice
      have cert :
          (6 : ℝ) - (1+(1-2*p-4*q)^2+2*(1-4*p-4*q)^2+2*(1-2*p-4*q)^2+
            2*(1-2*p-4*q)^2+128*(p^2+q^2)) =
          44*(2*q-p)*(2*q-p) + 112*(2*q-p)*(p-q) + 28*(2*q-p)*(1-4*p-4*q) +
            32*(p-q)*(1-4*p-4*q) + 2*(1-4*p-4*q)*(12*(p+q)-1) := by ring
      rw [cert]
      positivity

/-- D is the ordinary doubled trace, normalized so the half trace is one.
The two upper estimates are the triangle and two-edge comparisons. -/
theorem doubled (p q D err : ℝ) (hq : 0 ≤ q) (hl : q ≤ p)
    (hp : p ≤ 1/6) (hs : p+q ≤ 1/4) (he : 0 ≤ err)
    (triangle : D ≤ 1/8 + 6*p^2 + 4*q^2 + err)
    (vee : 1/12 ≤ p+q → 32*D ≤ budget p q + err) :
    D ≤ 3/16 + err := by
  rcases le_total (1/12 : ℝ) (p+q) with h|h
  · linarith [vee h, polygon p q hq hl hp h hs]
  · have hp0 : 0 ≤ p := hq.trans hl
    have small : (p+q)^2 ≤ (1/12:ℝ)^2 :=
      pow_le_pow_left₀ (add_nonneg hp0 hq) h 2
    nlinarith [mul_nonneg hp0 hq, sq_nonneg q]

/-- Invert without a smallness condition on the absolute errors. -/
theorem inverse (D err : ℝ) (hd : 0 < D) (h : D ≤ 3/16 + err) :
    16/3 - (256/9)*err ≤ 1/D := by
  apply (le_div_iff₀ hd).mpr
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h), sq_nonneg (D-3/16)]

#print axioms polygon
#print axioms doubled
#print axioms inverse
end MagneticFloor

