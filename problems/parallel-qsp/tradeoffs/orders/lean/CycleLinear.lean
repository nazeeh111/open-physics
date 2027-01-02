import CycleSimplex

/-!
# Contrasts beyond partitions

An arbitrary real linear combination of label values whose coefficients
sum to zero has the same bound by a maximum running prefix deficit.
-/

noncomputable section
open Finset
namespace Cycle

variable {n : ℕ} {X : Type*} {F : ℕ → X → ℝ} {M : ℕ → ℝ}

/-- Largest negative prefix sum of a vector. -/
def deficit (hn : 0 < n) (u : ℕ → ℝ) : ℝ :=
  (range n).sup' (nonempty_range_iff.mpr hn.ne') fun t => -∑ i ∈ range (t+1), u i

theorem vertex_contrast {t : ℕ} (ht : t ∈ range n)
    (u : ℕ → ℝ) (hu : ∑ i ∈ range n, u i = 0) :
    ∑ i ∈ range n, u i * vertex n t i = -∑ i ∈ range (t+1), u i := by
  have cut : {i ∈ range n | i ≤ t} = range (t+1) := by
    ext i
    simp only [mem_filter, mem_range]
    have h := mem_range.mp ht
    omega
  unfold vertex
  simp_rw [mul_sub, mul_ite, mul_one, mul_zero]
  rw [sum_sub_distrib, ← sum_mul, hu, zero_mul, zero_sub, ← sum_filter, cut]

theorem blend_contrast (hn : 0 < n) (p : ℕ → ℝ) (hp : Probability n p)
    (u : ℕ → ℝ) (hu : ∑ i ∈ range n, u i = 0) :
    ∑ i ∈ range n, u i * blend n p i ≤ deficit hn u := by
  unfold blend
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range n, p t * deficit hn u := by
      refine sum_le_sum fun t ht => ?_
      simp_rw [mul_left_comm _ (p t), ← mul_sum]
      rw [vertex_contrast ht u hu]
      exact mul_le_mul_of_nonneg_left
        (le_sup' (fun j => -∑ i ∈ range (j+1), u i) ht) (hp.1 t ht)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

/-- All zero-sum linear contrasts use one common system of offsets. -/
theorem linear_bound [Nonempty X] (hn : 0 < n) (h : Caps n F M) :
    ∃ c : ℕ → ℝ, ∑ i ∈ range n, c i = 0 ∧
       ∀ u : ℕ → ℝ, (∑ i ∈ range n, u i = 0) → ∀ x : X,
        ∑ i ∈ range n, u i * (F i x - c i) ≤ (∑ t ∈ range n, M t) * deficit hn u := by
  obtain ⟨nonneg, c, hc, repr⟩ := caps_simplex hn h
  refine ⟨c, hc, ?_⟩
  intro u hu x
  obtain ⟨p, hp, he⟩ := repr x
  let L := ∑ t ∈ range n, M t
  let b := mean n (fun j => F j x)
  have one : ∀ i ∈ range n, u i * (F i x - c i) =
      L * (u i * blend n p i) + u i * b := by
    intro i hi
    have eq : F i x - c i = L * blend n p i + b := by
      unfold L b
      linarith [he i hi]
    rw [eq]
    ring
  rw [sum_congr rfl one, sum_add_distrib, ← mul_sum, ← sum_mul, hu, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (blend_contrast hn p hp u hu) nonneg

end Cycle
