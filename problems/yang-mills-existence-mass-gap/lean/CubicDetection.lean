import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Finite detection of vector coefficients from translates with distinct
complex phase factors. No topology or finite-dimensionality of V is used. -/
namespace CubicDetection
open scoped BigOperators

variable {I V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Vanishing power moments through degree |s|-1 kill every coefficient.
Eliminating a node a replaces v_i by (z_i-z_a)v_i and costs one moment. -/
theorem vector_moments (s : Finset I) (z : I → ℂ) (distinct : Function.Injective z)
    (v : I → V) (moments : ∀ j < s.card, ∑ i ∈ s, z i ^ j • v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert a s ha ih =>
    have reduced (j : ℕ) (hj : j < s.card) :
        ∑ i ∈ s, z i ^ j • ((z i - z a) • v i) = 0 := by
      calc
        _ = ∑ i ∈ insert a s, z i ^ j • ((z i - z a) • v i) := by simp [ha]
        _ = (∑ i ∈ insert a s, z i ^ (j + 1) • v i) -
            z a • (∑ i ∈ insert a s, z i ^ j • v i) := by
          simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        _ = 0 := by
          rw [moments (j + 1) (by rw [Finset.card_insert_of_not_mem ha]; omega),
            moments j (by rw [Finset.card_insert_of_not_mem ha]; omega)]
          simp
    have eliminated := ih (fun i => (z i - z a) • v i) reduced
    have vanish (i : I) (hi : i ∈ s) : v i = 0 := by
      have hne : z i ≠ z a := fun h => ha (distinct h ▸ hi)
      exact (smul_eq_zero.mp (eliminated i hi)).resolve_left (sub_ne_zero.mpr hne)
    have hzero := moments 0 (by simp [ha])
    have hsum : ∑ i ∈ s, v i = 0 := Finset.sum_eq_zero (fun i hi => vanish i hi)
    simp only [pow_zero, one_smul, Finset.sum_insert ha, hsum, add_zero] at hzero
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · exact h ▸ hzero
    · exact vanish i h

/-- A window of |s| consecutive translates may start at any nonnegative
index when the phase factors are nonzero, as for a unitary translation. -/
theorem translated_window (s : Finset I) (z : I → ℂ) (distinct : Function.Injective z)
    (nonzero : ∀ i ∈ s, z i ≠ 0) (v : I → V) (q : ℕ)
    (moments : ∀ j < s.card, ∑ i ∈ s, z i ^ (q + j) • v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  have h := vector_moments s z distinct (fun i => z i ^ q • v i) (by
    intro j hj
    simpa only [smul_smul, ← pow_add, Nat.add_comm j q] using moments j hj)
  intro i hi
  exact (smul_eq_zero.mp (h i hi)).resolve_left (pow_ne_zero q (nonzero i hi))

#print axioms vector_moments
#print axioms translated_window
end CubicDetection
