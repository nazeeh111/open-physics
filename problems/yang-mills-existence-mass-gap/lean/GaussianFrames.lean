import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite parts of the Gaussian frame and scale cylinder arguments.
The ordered sum excludes a repeated index at every step. The geometric
and analytic hypotheses are separate from these finite inequalities. -/

namespace GaussianFrames

open scoped BigOperators
open Finset

variable {I : Type*}
section
variable [DecidableEq I]

/-- Ordered products on injective tuples, with an initial forbidden set. -/
noncomputable def ordered (s : Finset I) (w : I → ℝ) :
    ℕ → Finset I → ℝ
  | 0, _ => 1
  | n+1, used => ∑ i ∈ s \ used, w i * ordered s w n (insert i used)

/-- Deleting the largest k-1 terms leaves a remainder whose kth power
is bounded by the full distinct-index sum. This form also applies to
a lower bound on the remainder. -/
theorem distinct_product (s : Finset I) (w : I → ℝ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {R : ℝ} (hr : 0 ≤ R)
    (hm : ∀ u : Finset I, u.card < k → R ≤ ∑ i ∈ s \ u, w i)
    (n : ℕ) (u : Finset I) (h : n + u.card ≤ k) :
    R^n ≤ ordered s w n u := by
  induction n generalizing u with
  | zero => simp [ordered]
  | succ n ih =>
    rw [pow_succ, ordered]
    calc
      _ ≤ R^n * ∑ i ∈ s \ u, w i :=
        mul_le_mul_of_nonneg_left (hm u (by omega)) (by positivity)
      _ = ∑ i ∈ s \ u, w i * R^n := by rw [mul_comm, sum_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hh := mem_sdiff.mp hi
        apply mul_le_mul_of_nonneg_left _ (hw i hh.1)
        apply ih
        rw [card_insert_of_not_mem hh.2]
        omega

theorem discard_five (s : Finset I) (w : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {R : ℝ} (hr : 0 ≤ R)
    (hm : ∀ u : Finset I, u.card ≤ 5 → R ≤ ∑ i ∈ s \ u, w i) :
    R^6 ≤ ordered s w 6 ∅ :=
  distinct_product s w 6 hw hr (fun u hu => hm u (by omega)) 6 ∅ (by simp)

end

/-- Combining a strong fourth-power budget and simultaneous bounds for
the tail of the inverse-distance term on any finite set of links. -/
theorem weak_four (s : Finset I) (a g c : I → ℝ)
    (ha : ∀ i ∈ s, a i ≤ g i + c i)
    {B D : ℝ} (hg : ∑ i ∈ s, g i ^ 4 ≤ B)
    (hc : ∀ t : ℝ, 0 < t → t^4 * ((s.filter (fun i => t < c i)).card : ℝ) ≤ D)
    {t : ℝ} (ht : 0 < t) :
    t^4 * ((s.filter (fun i => t < a i)).card : ℝ) ≤ 16 * (B+D) := by
  have step (i : I) (hi : i ∈ s) :
      (if t < a i then t^4 else 0) ≤
        16 * (g i ^ 4 + (if t/2 < c i then (t/2)^4 else 0)) := by
    by_cases h : t < a i
    · rw [if_pos h]
      by_cases h' : t/2 < c i
      · rw [if_pos h']
        linarith only [show 0 ≤ g i ^ 4 by positivity]
      · rw [if_neg h']
        have hv : t/2 ≤ g i := by linarith [ha i hi]
        linarith only [pow_le_pow_left₀ (by positivity) hv 4]
    · rw [if_neg h]
      split <;> positivity
  have h := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter] at h
  simp only [sum_const, nsmul_eq_mul] at h
  rw [mul_comm (t^4)]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add hg ?_
  rw [mul_comm]
  exact hc (t/2) (by positivity)

/-- Conversion of the angular cutoff loss on a shell to a summable term. -/
theorem shell_cost {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    s^4 * (r⁻¹^2 * (r/s)^3)^2 = r^2 / s^2 := by
  field_simp
  ring

/-- The powers due to the two changes of variables in the line integral. -/
theorem pair_jacobian {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    (d/t)⁻¹^2 * (t⁻¹)^4 = d⁻¹^2 * (t⁻¹)^2 := by
  field_simp
  ring

/-- Decomposition of the gain in the polar comparison. -/
theorem polar_gain (d a b : ℝ) :
    a*(d^2/2) + b*(d^2/2) = (a+b)*d^2/2 := by ring

theorem polar_bound {d w a b : ℝ} (hd : 0 < d) (hs : 0 < a+b)
    (h : (a+b)*d^2/2 ≤ w*d) : d ≤ 2*w/(a+b) := by
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ hd
  linarith only [h]

end GaussianFrames

#print axioms GaussianFrames.distinct_product
#print axioms GaussianFrames.discard_five
#print axioms GaussianFrames.weak_four
#print axioms GaussianFrames.shell_cost
#print axioms GaussianFrames.pair_jacobian
#print axioms GaussianFrames.polar_gain
#print axioms GaussianFrames.polar_bound
