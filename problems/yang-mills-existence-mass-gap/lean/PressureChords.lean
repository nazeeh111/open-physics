import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Scalar identities for the thermal pressure comparison.
The density arguments and the limiting Wilson determinant are in the
paper. These declarations check only the displayed real algebra.
-/

namespace PressureChords

noncomputable def q : ℝ := 15 / 13
noncomputable def c : ℝ := 20 / 13
noncomputable def κ : ℝ := 15 / 1352

theorem geometry : q^3 < c ∧ c < q^4 ∧
    (q^(-3 : ℤ)-c⁻¹)/(q^(-3 : ℤ)-q^(-4 : ℤ)) = κ := by
  norm_num [q, c, κ]

theorem sign : 35 + 64 / c^4 - 99 / q^4 < 0 ∧
    35 + 64 / c - 99 / q = -46/5 ∧
    35/64 < 1/q^4 + (1/q^4)^2 + κ*(1/q^4)^3 := by
  norm_num [q,c,κ]

theorem roots (s : ℝ)
    (hp : s + s^2 + κ*s^3 = 35/64) : q*s < 1/q^3 := by
  have hu : s < 1/q^4 := by
    apply lt_of_not_ge
    intro h
    have hx := sign.2.2
    have h2 : (1/q^4)^2 ≤ s^2 := by
      exact pow_le_pow_left₀ (by norm_num [q]) h 2
    have h3 : κ*(1/q^4)^3 ≤ κ*s^3 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [q]) h 3)
        (by norm_num [κ])
    linarith
  norm_num [q] at hu ⊢
  linarith

theorem step (s a b d e : ℝ)
    (hp : s + s^2 + κ*s^3 = 35/64) :
    ((1+s+κ*s^2)*b + (1+κ*s)*d + κ*e) -
      s*((1+s+κ*s^2)*a + (1+κ*s)*b + κ*d)
      = b+d+κ*e - (35/64)*a := by
  rw [← hp]
  ring

theorem partialDrop (A B C D E : ℝ)
    (h : 35*A + 64*E - 99*B ≥ 0)
    (k : κ*(D-C) ≤ D-E) :
    (B-D) + κ*(D-C) ≤ 35/64*(A-B) := by
  linarith

theorem integralWeight (p y z : ℝ) :
    35*(p-z) -64*(z-y) = 35*p+64*y-99*z := by
  ring

theorem shift (A X Y Z b r : ℝ) (hr : 0 < r) :
    (7*(5*r*X-b+5*r*A)+4*(16*r*Y-b+16*r*A)-11*(9*r*Z-b+9*r*A))/r +
      46*b/(65*r) =
    35*(X-b/(13*r)) + 64*(Y-b/(20*r)) - 99*(Z-b/(15*r)) := by
  field_simp
  ring

theorem powerFactor (L M : ℝ) (h : 0 < M) :
    ((L^3*M)^3 / M^12) = (L/M)^9 := by
  field_simp
  ring

theorem groundConstant (p : ℝ) (h : 0 < p) :
    (p^3/4)^2 / ((2*p)^3 * (2*p^2)^2) = 1 / (2^9 * p) := by
  field_simp
  ring

end PressureChords

#print axioms PressureChords.geometry
#print axioms PressureChords.sign
#print axioms PressureChords.roots
#print axioms PressureChords.step
#print axioms PressureChords.partialDrop
#print axioms PressureChords.integralWeight
#print axioms PressureChords.shift
#print axioms PressureChords.powerFactor
#print axioms PressureChords.groundConstant
