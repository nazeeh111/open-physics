import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coordinate identities for the joining construction, including the
constant-free derivative bound, and accounting on the scale cylinder.
Analytic estimates and topology are not formalized here. -/
namespace GlobalGauges

open Finset
open scoped BigOperators

variable {I : Type*}

theorem variance_block (s : Finset I) (w a b : I → ℝ)
    (hw : ∑ i ∈ s, w i = 1)
    {x y : ℝ} (hx : ∑ i ∈ s, w i * a i = x)
    (hy : ∑ i ∈ s, w i * b i = y) :
    x*y + ∑ i ∈ s, w i * ((a i-x)*(b i-y)) = ∑ i ∈ s, w i * (a i*b i) := by
  have term (i : I) : w i*((a i-x)*(b i-y)) =
      w i*(a i*b i) - (w i*a i)*y - x*(w i*b i) + w i*(x*y) := by ring
  simp_rw [term]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      ← sum_mul, hx, hy, hw]
  ring

theorem centered_derivative (s : Finset I) (dw a : I → ℝ)
    (vanish : ∑ i ∈ s, dw i = 0) (x : ℝ) :
    ∑ i ∈ s, dw i * (a i - x) = ∑ i ∈ s, dw i * a i := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, vanish, zero_mul, sub_zero]

theorem overlap_differences (s : Finset I) (w a : I → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (b : ℝ) :
    b - ∑ i ∈ s, w i * a i = ∑ i ∈ s, w i * (b-a i) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hw, one_mul]

theorem nearest_control {L r C : ℝ} (hr : 0 < r)
    (hb : 1 ≤ C*r*L) : 1/r ≤ C*L := by
  rw [div_le_iff₀ hr]
  linarith only [hb]

theorem local_small_budget {D E : ℝ} (hD : 0 ≤ D)
    (he : 0 ≤ E) (hu : E ≤ 1) (hd : D ≤ E^2) :
    D ≤ 2 * (E^2/(1+E)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu hD]

theorem large_budget {E a : ℝ} (ha : 0 < a)
    (he : a ≤ E) : 1+E ≤ ((1+a)/a)^2 * (E^2/(1+E)) := by
  have h0 : 0 < E := ha.trans_le he
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h : 1+E ≤ (1+a)/a*E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [he]
  rw [← mul_pow, ← pow_two]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- A uniform bound on the number of points follows from the exact
critical exponent, including the no-bad-cell conclusion. -/
theorem no_bad_cells (s : Finset I) {T : ℝ}
    (bound : ∑ _i ∈ s, (1 : ℝ) ≤ T) (small : T < 1) : s = ∅ := by
  have step : (s.card : ℝ) < 1 := by simpa using bound.trans_lt small
  have h : s.card < 1 := by exact_mod_cast step
  exact card_eq_zero.mp (by omega)

/-- Summation by a covering list and cancellation of the mark counts. -/
theorem shell_discrepancy (s t : Finset I) (energy marks : I → ℝ)
    (per : ∀ i, |energy i - marks i| ≤ 1)
    (balance : ∑ i ∈ s, marks i = ∑ i ∈ t, marks i) :
    ∑ i ∈ s, energy i - ∑ i ∈ t, energy i ≤ (s.card : ℝ) + t.card := by
  have hi : ∑ i ∈ s, (energy i - marks i) ≤ ∑ _i ∈ s, (1:ℝ) :=
    sum_le_sum (fun i _ => (abs_le.mp (per i)).2)
  have lo : ∑ _i ∈ t, (-1:ℝ) ≤ ∑ i ∈ t, (energy i - marks i) :=
    sum_le_sum (fun i _ => (abs_le.mp (per i)).1)
  simp [sum_sub_distrib] at hi lo
  linarith only [balance, hi, lo]

end GlobalGauges

#print axioms GlobalGauges.variance_block
#print axioms GlobalGauges.centered_derivative
#print axioms GlobalGauges.overlap_differences
#print axioms GlobalGauges.nearest_control
#print axioms GlobalGauges.local_small_budget
#print axioms GlobalGauges.large_budget
#print axioms GlobalGauges.no_bad_cells
#print axioms GlobalGauges.shell_discrepancy
