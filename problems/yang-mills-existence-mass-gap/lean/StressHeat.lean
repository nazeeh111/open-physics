import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Selected algebraic ingredients of "Energy weights and local improvements of
the stress tensor". The formulas for the field symbols, measure disintegration,
analytic probability estimate, and quasianalyticity require separate proofs.
-/

noncomputable section
namespace StressHeat

/-- A uniform upper bound for the exponent after the linear term is absorbed.
In the paper x is the cube root of the nonnegative weight exponent. -/
theorem cubic_absorb {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) :
    -(x^3)/4 + B*x^2 ≤ 64*B^3 := by
  by_cases h : x ≤ 8*B
  · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) hB
    nlinarith only [h1, mul_nonneg hx (sq_nonneg x)]
  · have h1 := mul_nonneg (show 0 ≤ x-8*B by linarith) (sq_nonneg x)
    nlinarith only [h1, mul_nonneg hB (sq_nonneg x), mul_nonneg hB (sq_nonneg B)]

/-- Canonical normalization with the common inverse power of π removed. -/
def moment (k : ℕ) : ℕ :=
  960 * 4^k * (k+4).factorial * (k+1).factorial

theorem normalized_zero : moment 0 = 6 * 3840 := by decide

theorem moment_step (k : ℕ) :
    moment (k+1) = 4 * (k+5) * (k+2) * moment k := by
  unfold moment
  rw [show k + 1 + 4 = k + 4 + 1 by ring, Nat.factorial_succ (k+4),
      Nat.factorial_succ (k+1), pow_succ]
  ring

/-- Ratio identity after projecting the top power on the preceding one. -/
theorem leading_residual (k : ℕ) :
    (moment k * moment (k+2) - (moment (k+1))^2 : ℤ) *
       ((k:ℤ)+6) * ((k:ℤ)+3) =
    (moment k : ℤ) * moment (k+2) * (2*(k:ℤ)+8) := by
  rw [show k+2=k+1+1 by ring, moment_step (k+1), moment_step k]
  push_cast
  ring


/-- Two steps of the three-term recurrence using the value at zero. -/
theorem packet_coefficient {n ap a am : ℝ} (fp f fm : ℝ)
    (hp : (n+2)*ap = -(n+1)*a) (hm : (n-1)*am = -n*a) :
    (n+1)*(n+2)*ap*fp + ((n+1)^2+n^2)*a*f + n*(n-1)*am*fm =
      a*((n+1)^2*(f-fp) + n^2*(f-fm)) := by
  rw [mul_assoc (n+1) (n+2) ap, hp, mul_assoc n (n-1) am, hm]
  ring

theorem derivative_cancel (n : ℝ) :
    -2*(2*n+1)*(n+1) + 2*(2*n^2+2*n+1) = -2*n := by
  ring

/-- Hölder interpolation of the packet moments with unit constants.
The displayed powers clear all fractional roots. -/
theorem packet_interpolation {L m0 m4 m3 K : ℝ} (hl : 0 < L)
    (h0 : m0 ≤ L) (h4 : m4*L^3 ≤ 1) (h4p : 0 ≤ m4)
    (hk : L ≤ K) (hi : m3^4 ≤ m0*m4^3) :
    m3^4 * (L^4)^4 ≤ (K^2)^4 := by
  have h03 := hi.trans (mul_le_mul_of_nonneg_right h0 (pow_nonneg h4p 3))
  have hw := pow_le_pow_left₀ (mul_nonneg h4p (pow_nonneg hl.le 3)) h4 3
  calc
    _ ≤ L*m4^3 * (L^4)^4 :=
      mul_le_mul_of_nonneg_right h03 (pow_nonneg (pow_nonneg hl.le _) _)
    _ = (m4*L^3)^3 * L^8 := by ring
    _ ≤ (1:ℝ)^3 * L^8 := mul_le_mul_of_nonneg_right hw (pow_nonneg hl.le 8)
    _ = L^8 := by ring
    _ ≤ K^8 := pow_le_pow_left₀ hl.le hk 8
    _ = _ := by ring

#print axioms cubic_absorb
#print axioms normalized_zero
#print axioms moment_step
#print axioms leading_residual
#print axioms packet_coefficient
#print axioms derivative_cancel
#print axioms packet_interpolation

end StressHeat
