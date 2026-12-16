import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Algebraic steps for "Stretched exponential spectral bounds from local currents".
The integration by parts on the current domain and the Gevrey bounds are
analytic inputs, not postulates in this file.
-/

namespace CurrentMoments

/-- The quadratic completion after skew integration by parts.
  a is the leading squared norm, b the mixed pairing with w',
  d the integral of the second logarithmic derivative of w, and
  e the integral of (w')²/w in logarithmic coordinates. -/
theorem square (a b d e : ℝ) (skew : 2*b = -d) :
    a - d/4 = (a + b + e/4) + (d-e)/4 := by
  linarith

/-- Two applications of a square bound to the weighted commutator
estimate. Constants can be included in b and c before application. -/
theorem absorb (x y q b c : ℝ)
    (hq : 1 ≤ q) (hb : 0 ≤ b) (hbc : q*b ≤ c)
    (cost : x^2 + q*y^2 ≤ b*x + c*y) :
    q*y ≤ 2*c := by
  have hq0 : 0 < q := by linarith
  have hbc' : b ≤ c := by
    linarith [mul_le_mul_of_nonneg_right hq hb]
  by_contra! hy
  have hby : b < y := by
    apply lt_of_mul_lt_mul_left _ hq0.le
    linarith
  have hy0 : 0 < y := lt_of_le_of_lt hb hby
  have h1 := mul_lt_mul_of_pos_right hy hy0
  have h2 := mul_le_mul_of_nonneg_right hbc' hy0.le
  have h3 := mul_le_mul_of_nonneg_left hby.le hb
  nlinarith [sq_nonneg (x-b/2)]

/-- In the moment recursion, j is the remaining number of steps and l
the number of additional first order operators already chosen.
The endpoint cost G may include constants for the fixed total order.
Only the factorial lower ratio of G is needed for both branches. -/
theorem factorialGain (C : ℝ) (hC : 0 ≤ C)
    (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ)
    (hG : ∀ l, 0 ≤ G l)
    (ratio : ∀ l : ℕ, ((l : ℝ)+1)*G l ≤ G (l+1))
    (init : ∀ l, F 0 l ≤ G l)
    (step : ∀ j l : ℕ, ((j:ℝ)+1)^2*F (j+1) l ≤
                       C*(((j:ℝ)+1)*F j l + F j (l+1)))
    (j l : ℕ) :
    (j.factorial : ℝ)^2*F j l ≤ (2*C)^j*G (j+l) := by
  induction j generalizing l with
  | zero => simpa using init l
  | succ j ih =>
    have left : ((j:ℝ)+1) * G (j+l) ≤ G (j+l+1) := by
      apply le_trans _ (ratio (j+l))
      apply mul_le_mul_of_nonneg_right _ (hG _)
      rw [Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) l]
    have a := mul_le_mul_of_nonneg_left (ih l) (show 0 ≤ (j:ℝ)+1 by positivity)
    have d := mul_le_mul_of_nonneg_left left (show 0 ≤ (2*C)^j by positivity)
    have e := ih (l+1)
    rw [← Nat.add_assoc] at e
    have s := mul_le_mul_of_nonneg_left (step j l) (sq_nonneg (j.factorial : ℝ))
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        pow_succ (2 * C) j]
    have hj : j.succ + l = j + l + 1 := Nat.succ_add j l
    rw [hj]
    calc
      _ ≤ C*(((j:ℝ)+1)*((j.factorial : ℝ)^2*F j l) +
                   (j.factorial : ℝ)^2*F j (l+1)) := by linarith
      _ ≤ C*((2*C)^j*G (j+l+1)+(2*C)^j*G (j+l+1)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact add_le_add (by linarith) e
      _ = _ := by ring

#print axioms square
#print axioms absorb
#print axioms factorialGain

end CurrentMoments
