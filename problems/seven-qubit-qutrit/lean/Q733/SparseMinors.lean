import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Alternating coordinates for the two unconstrained companion directions.
All sums below are finite, with complex coefficients. -/
namespace Q733.SparseMinors
noncomputable section
open Finset
set_option maxHeartbeats 1500000

abbrev Row := Fin 2 → ℂ

def minor (u v : Row) : ℂ := u 0 * v 1 - u 1 * v 0

theorem alternating (u v : Row) : minor u v = -minor v u := by
  unfold minor
  ring

theorem plucker (a b c d : Row) :
    minor a b * minor c d - minor a c * minor b d + minor a d * minor b c = 0 := by
  unfold minor
  ring

theorem last_two (a b c d : Row) (r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0)
    (ac : minor a c = 0) (ad : minor a d = 0)
    (relation : r * minor a b + s * minor c d = 0) :
    minor a b = 0 ∧ minor c d = 0 := by
  have p := plucker a b c d
  rw [ac, ad, zero_mul, zero_mul, sub_zero, add_zero] at p
  rcases mul_eq_zero.mp p with hab|hcd
  · rw [hab, mul_zero, zero_add] at relation
    exact ⟨hab, (mul_eq_zero.mp relation).resolve_left hs⟩
  · rw [hcd, mul_zero, add_zero] at relation
    exact ⟨(mul_eq_zero.mp relation).resolve_left hr, hcd⟩

variable {ι κ : Type*}

def independent (R : ι → Row) :=
  ∀ a b : ℂ, (∀ i, a * R i 0 + b * R i 1 = 0) → a = 0 ∧ b = 0

theorem nonzero_minor (R : ι → Row) (h : independent R) :
    ∃ i j, minor (R i) (R j) ≠ 0 := by
  by_contra hn
  have vanish (i j : ι) : minor (R i) (R j) = 0 :=
    by_contradiction fun e => hn ⟨i, j, e⟩
  have first (i : ι) : R i 0 = 0 := by
    refine (h (-(R i 1)) (R i 0) ?_).2
    intro j
    have v := vanish i j
    unfold minor at v
    linear_combination v
  exact one_ne_zero (h 1 0 (by intro i; simp [first i])).1

variable [Fintype ι]

def liftRow (z : ι → ℂ) (R : ι → Row) : Row := fun a => ∑ i, z i * R i a

theorem free_rows (Z : κ → ι → ℂ) (R : ι → Row)
    (h : independent (fun t => liftRow (Z t) R)) : independent R := by
  intro a b zero
  apply h a b
  intro t
  unfold liftRow
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  linear_combination (Z t i) * zero i

theorem physical_minors (u v : ι → ℂ) (R : ι → Row) :
    minor (liftRow u R) (liftRow v R) =
      ∑ i, ∑ j, u i * v j * minor (R i) (R j) := by
  unfold minor liftRow
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem wedged_equation (a : ι → ℂ) (R : ι → Row)
    (row : ∀ t, ∑ i, a i * R i t = 0) (b : Row) :
    ∑ i, a i * minor (R i) b = 0 := by
  have aux (i : ι) : a i * minor (R i) b =
      (a i * R i 0) * b 1 - (a i * R i 1) * b 0 := by
    unfold minor
    ring
  simp_rw [aux]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, row, row]
  ring

theorem test_single_term [DecidableEq ι] (a : ι → ℂ) (R : ι → Row) (p q : ι)
    (h : ∑ i, a i * minor (R i) (R q) = 0)
    (zero : ∀ i, i ≠ p → a i * minor (R i) (R q) = 0) (u : a p ≠ 0) :
    minor (R p) (R q) = 0 := by
  rw [Finset.sum_eq_single p (fun i _ hi => zero i hi)
    (fun hn => False.elim (hn (mem_univ p)))] at h
  exact (mul_eq_zero.mp h).resolve_left u

theorem two_rows (x y a b c d : ℂ) (p : a*x + b*y = 0) (q : c*x + d*y = 0) :
    (a*d-b*c)*x = 0 ∧ (a*d-b*c)*y = 0 := by
  constructor
  · linear_combination d*p - b*q
  · linear_combination a*q - c*p

end
end Q733.SparseMinors
