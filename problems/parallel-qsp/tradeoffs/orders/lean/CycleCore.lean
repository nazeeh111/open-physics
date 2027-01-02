import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cyclic contrast and its simplex

There are n labels numbered from zero. The test type can be infinite.
At each test a directed log difference is bounded by the same edge cap.
These caps need not be nonnegative individually.
-/

noncomputable section
open Finset
namespace Cycle

variable {X : Type*} {n : ℕ}

/-- Real log values, with only labels below n used. -/
def contrast (n : ℕ) (F : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  F t x - F ((t + 1) % n) x

/-- A test-independent cap for each directed edge, including the wrap edge. -/
def Caps (n : ℕ) (F : ℕ → X → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ t ∈ range n, ∀ x, contrast n F t x ≤ M t

/-- The unused part of an edge cap at a test. -/
def slack (n : ℕ) (F : ℕ → X → ℝ) (M : ℕ → ℝ) (x : X) (t : ℕ) : ℝ :=
  M t - contrast n F t x

/-- Vertex indexed by the edge t. The prefix has length t+1. -/
def vertex (n t i : ℕ) : ℝ :=
  ((t + 1 : ℕ) : ℝ) / n - if i ≤ t then 1 else 0

/-- A weighted sum of prefix vertices, of arbitrary total mass. -/
def blend (n : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ t ∈ range n, a t * vertex n t i

/-- The mean of a list of n values. -/
def mean (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, g i) / n

/-- The additive offsets depend only on the edge caps. -/
def offset (n : ℕ) (M : ℕ → ℝ) (i : ℕ) : ℝ :=
  mean n (fun j => ∑ t ∈ range j, M t) - ∑ t ∈ range i, M t

theorem mean_mul (hn : 0 < n) (g : ℕ → ℝ) :
    (n : ℝ) * mean n g = ∑ i ∈ range n, g i := by
  have hr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold mean
  field_simp

theorem offset_zero (hn : 0 < n) (M : ℕ → ℝ) :
    ∑ i ∈ range n, offset n M i = 0 := by
  unfold offset
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mean_mul hn, sub_self]

theorem contrast_sum (F : ℕ → X → ℝ) (x : X) (m : ℕ) (hm : m ≤ n) :
    ∑ t ∈ range m, contrast n F t x = F 0 x - F (m % n) x := by
  have H := sum_range_sub' (fun i => F (i % n) x) m
  simp only [Nat.zero_mod] at H
  rw [← H]
  refine sum_congr rfl fun t ht => ?_
  dsimp [contrast]
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp ht) hm)]

theorem slack_total (F : ℕ → X → ℝ) (M : ℕ → ℝ) (x : X) :
    ∑ t ∈ range n, slack n F M x t = ∑ t ∈ range n, M t := by
  simp only [slack, sum_sub_distrib, contrast_sum F x n le_rfl,
    Nat.mod_self, sub_self, sub_zero]

theorem slack_nonneg {F : ℕ → X → ℝ} {M : ℕ → ℝ} (h : Caps n F M)
    (x : X) (t : ℕ) (ht : t ∈ range n) : 0 ≤ slack n F M x t :=
  sub_nonneg.mpr (h t ht x)

theorem total_nonneg [Nonempty X] {F : ℕ → X → ℝ} {M : ℕ → ℝ} (h : Caps n F M) :
    0 ≤ ∑ i ∈ range n, M i := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← slack_total F M x]
  exact sum_nonneg (slack_nonneg h x)

theorem vertex_zero (hn : 0 < n) {t : ℕ} (ht : t ∈ range n) :
    ∑ i ∈ range n, vertex n t i = 0 := by
  have hr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have cut : {i ∈ range n | i ≤ t} = range (t + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    have := mem_range.mp ht
    omega
  unfold vertex
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_boole, cut, card_range]
  field_simp

theorem blend_zero (hn : 0 < n) (a : ℕ → ℝ) :
    ∑ i ∈ range n, blend n a i = 0 := by
  unfold blend
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  rw [← mul_sum, vertex_zero hn ht, mul_zero]

theorem blend_step (a : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    blend n a (i+1) - blend n a i = a i := by
  unfold blend
  rw [← sum_sub_distrib]
  have e : ∀ t : ℕ, a t * vertex n t (i+1) - a t * vertex n t i =
      if t = i then a t else 0 := by
    intro t
    by_cases p : t = i
    · subst t
      simp [vertex]
      ring
    · by_cases h : i ≤ t
      · have q : i+1 ≤ t := by omega
        simp [vertex, h, q, p]
      · have q : ¬ i+1 ≤ t := by omega
        simp [vertex, h, q, p]
  simp_rw [e]
  rw [sum_ite_eq', if_pos (mem_range.mpr hi)]

theorem blend_prefix (a : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    blend n a i - blend n a 0 = ∑ t ∈ range i, a t := by
  rw [← sum_range_sub (blend n a) i]
  exact sum_congr rfl fun _ ht => blend_step a (lt_of_lt_of_le (mem_range.mp ht) hi)

/-- Explicit slack coordinates. No appeal to separation of convex sets is needed. -/
theorem centered_identity (hn : 0 < n) (F : ℕ → X → ℝ) (M : ℕ → ℝ) (x : X)
    (i : ℕ) (hi : i ∈ range n) :
    F i x - mean n (fun j => F j x) - offset n M i = blend n (slack n F M x) i := by
  let a := slack n F M x
  let c := F 0 x - blend n a 0 - mean n (fun j => ∑ t ∈ range j, M t)
  have one : ∀ j ∈ range n, F j x - offset n M j - blend n a j = c := by
    intro j hj
    have h := mem_range.mp hj
    have b := blend_prefix a h.le
    have s : ∑ t ∈ range j, a t = (∑ t ∈ range j, M t) - (F 0 x - F j x) := by
      unfold a slack
      rw [sum_sub_distrib, contrast_sum F x j h.le, Nat.mod_eq_of_lt h]
    unfold c offset
    linarith
  have totals := sum_congr (s₁ := range n) rfl one
  rw [sum_sub_distrib, sum_sub_distrib, offset_zero hn, blend_zero hn, sub_zero,
    sub_zero, sum_const, card_range, nsmul_eq_mul] at totals
  have key : mean n (fun j => F j x) = c := by
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
    rw [mean_mul hn]
    exact totals
  change _ = blend n a i
  linarith [one i hi]

end Cycle
