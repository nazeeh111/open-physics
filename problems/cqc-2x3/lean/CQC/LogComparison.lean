import CQC.Radial

/-! Integrate a comparison of two finite sums of resolvents. Zero weights
are allowed, and no logarithm identity is applied on their support. -/

noncomputable section
namespace CQC.Entropy
open Finset Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mix (t r : ℝ) : ℝ := 1 - t + t*r

theorem mix_pos {t r : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    0 < mix t r := by
  unfold mix
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (mul_nonneg ht.1.le hr)

def logPath (p r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, -p i * Real.log (mix t (r i))

def curve (p r : ι → ℝ) (t : ℝ) : ℝ := ∑ i, p i / mix t (r i)

private theorem logPath_cont {p r : ι → ℝ}
    (hs : ∀ i, p i ≠ 0 → 0 < r i) :
    ContinuousOn (logPath p r) (Icc 0 1) := by
  unfold logPath
  apply continuousOn_finset_sum
  intro i _
  by_cases h : p i = 0
  · simp only [h, neg_zero, zero_mul]
    exact continuousOn_const
  apply continuousOn_const.mul
  apply ContinuousOn.log
  · unfold mix
    fun_prop
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · simp [← h0, mix]
    exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h0 (hs i h))).ne'

private theorem logPath_deriv {p r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (logPath p r) ((curve p r t - ∑ i, p i) / t) t := by
  let f := fun i (s : ℝ) => -p i * Real.log (mix s (r i))
  have h : ∀ i ∈ (univ : Finset ι), HasDerivAt (f i)
      ((p i / mix t (r i) - p i) / t) t := by
    intro i _
    have h1 := mix_pos ht (hr i)
    have h2 : HasDerivAt (fun s => mix s (r i)) (-1 + r i) t := by
      unfold mix
      simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_id' t).mul_const (r i)))
    have heq : (p i / mix t (r i) - p i) / t =
        -p i * ((-1 + r i) / mix t (r i)) := by
      have h3 := ht.1.ne'
      field_simp [h1.ne']
      unfold mix
      ring
    rw [heq]
    exact (h2.log h1.ne').const_mul _
  simpa only [curve, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib] using HasDerivAt.sum h

/-- A scalar comparison sufficient for the measurement inequality for
relative entropy. The second argument to each path is the ratio of
the reference mass to the signal mass on its positive support. -/
theorem scaled_log_comparison {c : ℝ} {p r : ι → ℝ} {q u : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ j, 0 ≤ u j)
    (hp : ∀ i, p i ≠ 0 → 0 < r i)
    (hq : ∀ j, q j ≠ 0 → 0 < u j)
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, curve p r t - ∑ i, p i ≤ c * (curve q u t - ∑ j, q j)) :
    ∑ i, -p i * Real.log (r i) ≤ c * ∑ j, -q j * Real.log (u j) := by
  let f := fun t => c * logPath q u t - logPath p r t
  let g := fun t => c * ((curve q u t - ∑ j, q j) / t) - (curve p r t - ∑ i, p i) / t
  have h : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
    · exact (continuousOn_const.mul (logPath_cont hq)).sub (logPath_cont hp)
    · intro t ht
      rw [interior_Icc] at ht
      exact (((logPath_deriv hu ht).const_mul c).sub (logPath_deriv hr ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      unfold g
      rw [← mul_div_assoc]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (hc t ht) ht.1.le)
  have x := h (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) (by norm_num)
  simpa [f, logPath, mix, sub_nonneg] using x

/-- A scalar comparison sufficient for the measurement inequality for
relative entropy. The second argument to each path is the ratio of
the reference mass to the signal mass on its positive support. -/
theorem log_comparison {p r : ι → ℝ} {q u : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ j, 0 ≤ u j)
    (hp : ∀ i, p i ≠ 0 → 0 < r i)
    (hq : ∀ j, q j ≠ 0 → 0 < u j)
    (hm : ∑ i, p i = ∑ j, q j)
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, curve p r t ≤ curve q u t) :
    ∑ i, -p i * Real.log (r i) ≤ ∑ j, -q j * Real.log (u j) := by
  have h := scaled_log_comparison (c := 1) (p := p) (q := q) hr hu hp hq
    (fun t ht => by rw [hm, one_mul]; exact sub_le_sub (hc t ht) le_rfl)
  simpa only [one_mul] using h

end CQC.Entropy
