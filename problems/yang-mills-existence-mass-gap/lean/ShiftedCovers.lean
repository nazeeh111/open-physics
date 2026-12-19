import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite estimates for "Shifted Wilson pressures at arbitrary real
displacements". These arguments cover the algebra after a spectral
moment bound and the complete finite real Gram inequality for testing
an atom. They make no lattice, analytic or spectral-limit postulate.
-/

namespace ShiftedCovers

open Finset

/-- Propagate a single spectral moment past the unmatched columns. -/
theorem moment_tail {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b r : ℝ)
    (m n : ℕ) (hr : 0 ≤ r) (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ r)
    (hB : ∑ i ∈ s, f i ^ m ≤ b) :
    ∑ i ∈ s, f i ^ (m+n) ≤ r^n*b := by
  calc
    _ ≤ ∑ i ∈ s, r^n * f i ^ m := by
      refine sum_le_sum fun i hi => ?_
      rw [pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h i hi).1 (h i hi).2 n) (pow_nonneg (h i hi).1 m)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hB (pow_nonneg hr n)

theorem blocked_power (x : ℝ) (j : ℕ) : (x^j)^6=x^(6*j) := by
  rw [← pow_mul, Nat.mul_comm]

theorem blocked_six {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b r : ℝ)
    (j n : ℕ) (hr : 0 ≤ r) (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ r)
    (hB : ∑ i ∈ s, (f i ^ j)^6 ≤ b^6) :
    ∑ i ∈ s, f i ^ (6*j+n) ≤ r^n*b^6 := by
  apply moment_tail s f _ _ _ _ hr h
  simpa only [blocked_power] using hB

/-- Changing the long generator kills both mesh transverse shifts. -/
theorem realign (k J N t u : ℤ) :
    (k*N)*J - (k*J)*N=0 ∧
    (k*N)*u-(k*u)*N=0 ∧
    (k*N)*t*J = (k*J)*N*t := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem cover_degree (k t v L : ℝ) (hL : L ≠ 0) :
    ((k*L/v)*t)/L = k*t/v := by
  rw [div_eq_iff hL]
  ring

theorem short_volume (d t a v L : ℝ)
    (hd : 0 < d) (ht : 0 < t) (hL : 0 < L) :
    (3*v/d)*(d*(2*a)*L^2)/(t*L^3) = 6*v/L*(a/t) := by
  field_simp
  ring

theorem split_sum (a b x : ℝ) (h : a + b ≠ 0) :
    (1-x) + x*(a/(a+b)) + x*(b/(a+b)) = 1 := by
  field_simp
  ring

theorem cancel_bulk (α m x y C z : ℝ) :
    (1-α)*(m*y-z)+α*(x-z+C)+z-x = (1-α)*(m*y-x)+α*C := by
  ring

theorem contrast (α m x y C w : ℝ) (hα : α ≤ 1) (hm : 0 ≤ m)
    (hy : y ≤ x) (h : w ≤ (1-α)*m*y + α*x + C) :
    w-x ≤ -(1-α)*(1-m)*x+C := by
  have hxy := mul_le_mul_of_nonneg_left hy (mul_nonneg (sub_nonneg.mpr hα) hm)
  linarith only [hxy,h]

theorem rectangle (a b w z K : ℝ)
    (hr : 0 ≤ a) (hz : z ≤ w)
    (h : w - a*z ≤ b*K) : (1-a)*w ≤ b*K := by
  linarith only [h, mul_le_mul_of_nonneg_left hz hr]

theorem uniform_loss (x y p a b d : ℝ)
    (hx : a ≤ x) (hy : b ≤ y) (hp : d ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    a*b*d ≤ x*y*p := by
  exact mul_le_mul (mul_le_mul hx hy hb (ha.trans hx)) hp hd
    (mul_nonneg (ha.trans hx) (hb.trans hy))

/-- Sum the real and imaginary components of the spatial character. -/
theorem gram_sum {ι : Type*} (s : Finset ι) (X Y : ι → ℝ) :
    (∑ i ∈ s, X i)^2 + (∑ i ∈ s, Y i)^2 =
      ∑ i ∈ s, ∑ j ∈ s, (X i*X j + Y i*Y j) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem gram_exchange {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (X Y : ι → κ → ℝ) (w : κ → ℝ) :
    (∑ p ∈ u, w p*((∑ i ∈ s, X i p)^2 + (∑ i ∈ s, Y i p)^2)) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ u, w p*(X i p*X j p + Y i p*Y j p) := by
  simp only [gram_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gram_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → ι → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hd : ∀ i ∈ s, A i i ≤ 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j ≤ ε) :
    (∑ i ∈ s, ∑ j ∈ s, A i j) ≤ (s.card : ℝ)*(1+(s.card : ℝ)*ε) := by
  calc
    _ ≤ ∑ _i ∈ s, (1+(s.card : ℝ)*ε) := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ j ∈ s, ((if i = j then (1 : ℝ) else 0)+ε) := by
          refine sum_le_sum fun j hj => ?_
          by_cases h : i = j
          · subst j
            simpa using (hd i hi).trans (le_add_of_nonneg_right he)
          · simpa [h] using ho i hi j hj h
        _ = _ := by simp [Finset.sum_add_distrib, hi]
    _ = _ := by simp

/-- Single momentum mass tested by all differences of a finite array. -/
theorem atom_test {ι κ : Type*} [DecidableEq ι]
    (s : Finset ι) (u : Finset κ) (X Y : ι → κ → ℝ) (w : κ → ℝ)
    (q : κ) (hq : q ∈ u) (hw : ∀ p ∈ u, 0 ≤ w p)
    (hx : ∀ i ∈ s, X i q = 1) (hy : ∀ i ∈ s, Y i q = 0)
    (ε : ℝ) (he : 0 ≤ ε)
    (hd : ∀ i ∈ s, (∑ p ∈ u, w p*(X i p*X i p + Y i p*Y i p)) ≤ 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∑ p ∈ u, w p*(X i p*X j p + Y i p*Y j p)) ≤ ε) :
    w q*(s.card : ℝ)^2 ≤ (s.card : ℝ)*(1+(s.card : ℝ)*ε) := by
  calc
    _ = w q*((∑ i ∈ s, X i q)^2 + (∑ i ∈ s, Y i q)^2) := by
      rw [sum_congr rfl hx, sum_congr rfl hy]
      simp
    _ ≤ ∑ p ∈ u, w p*((∑ i ∈ s, X i p)^2 + (∑ i ∈ s, Y i p)^2) := by
      exact single_le_sum (f := fun p => w p*((∑ i ∈ s, X i p)^2 +
        (∑ i ∈ s, Y i p)^2)) (fun p hp =>
          mul_nonneg (hw p hp) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hq
    _ ≤ _ := by
      rw [gram_exchange]
      exact gram_bound s _ ε he hd ho

theorem atom_divide (w m ε : ℝ) (hm : 0 < m)
    (h : w*m^2 ≤ m*(1+m*ε)) : w ≤ 1/m+ε := by
  apply le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
  apply h.trans
  exact le_of_eq (by field_simp; ring)

#print axioms moment_tail
#print axioms blocked_power
#print axioms blocked_six
#print axioms realign
#print axioms cover_degree
#print axioms short_volume
#print axioms split_sum
#print axioms cancel_bulk
#print axioms contrast
#print axioms rectangle
#print axioms uniform_loss
#print axioms gram_sum
#print axioms gram_exchange
#print axioms gram_bound
#print axioms atom_test
#print axioms atom_divide

end ShiftedCovers
