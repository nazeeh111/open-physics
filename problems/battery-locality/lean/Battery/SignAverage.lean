import Battery.PositiveSeries
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A finite interpolation formula for the commuting constant

Use a sign function of period four which changes sign at every even
integer. For two arguments at distance at most two, averaging the product
over shifts in [0,2] gives one minus that distance. On a finite spectrum
the average is just a finite sum of interval lengths. Shifting the second
argument by one gives the signed energy difference on the entire band.
-/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Band

open Positive (gap positiveLevels gap_pos sum_gap)

def tile (x : ℝ) : ℤ := ⌊x / 2⌋
def offset (x : ℝ) : ℝ := x - 2 * (tile x : ℝ)
def orientation (x : ℝ) : ℝ := (-1 : ℝ) ^ tile x
def step (t r : ℝ) : ℝ := if t ≤ r then 1 else -1
def stripe (t x : ℝ) : ℝ := orientation x * step t (offset x)

lemma offset_bounds (x : ℝ) : 0 ≤ offset x ∧ offset x < 2 := by
  unfold offset tile
  constructor
  · linarith [Int.floor_le (x / 2)]
  · linarith [Int.lt_floor_add_one (x / 2)]

lemma orientation_sq (x : ℝ) : orientation x * orientation x = 1 := by
  rw [orientation, ← mul_zpow]
  simp

lemma stripe_sq (t x : ℝ) : stripe t x * stripe t x = 1 := by
  rw [stripe, mul_mul_mul_comm, orientation_sq, one_mul]
  unfold step
  split <;> norm_num

lemma orientation_shift {x y : ℝ} (h : x ≤ y) (h' : y ≤ x + 2) :
    orientation x * orientation y * (1 - |offset x - offset y|) = 1 - (y - x) := by
  have hx := offset_bounds x
  have hy := offset_bounds y
  unfold offset at hx hy ⊢
  have h₁ : (tile x : ℝ) < (tile y : ℝ) + 1 := by linarith
  have h₂ : (tile y : ℝ) < (tile x : ℝ) + 2 := by linarith
  have he : tile x < tile y + 1 := by exact_mod_cast h₁
  have hf : tile y < tile x + 2 := by exact_mod_cast h₂
  rcases (show tile y = tile x ∨ tile y = tile x + 1 by omega) with ht | ht
  · have ho : orientation y = orientation x := by rw [orientation, orientation, ht]
    rw [ho, orientation_sq, ht, abs_of_nonpos (by linarith)]
    ring
  · have ho : orientation y = -orientation x := by
      rw [orientation, orientation, ht, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]
    rw [ho, mul_neg, orientation_sq, ht, Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith)]
    ring

/-- Telescoping the lengths of a partition of [0,2]. -/
lemma initial {L : Finset ℝ} {x : ℝ} (hx : x ∈ L) (hp : 0 ≤ x) :
    (∑ t ∈ positiveLevels L, if t ≤ x then gap (positiveLevels L) t else 0) = x := by
  rw [← sum_filter]
  rcases hp.eq_or_lt with hx0 | hx0
  · subst x
    exact sum_eq_zero fun t ht =>
      ((not_lt_of_ge (mem_filter.mp ht).2) (mem_filter.mp (mem_filter.mp ht).1).2).elim
  · exact sum_gap (mem_filter.mpr ⟨hx, hx0⟩)

lemma partition {L : Finset ℝ} (h : 2 ∈ L) (hle : ∀ t ∈ L, t ≤ 2) :
    ∑ t ∈ positiveLevels L, gap (positiveLevels L) t = 2 := by
  have hs := sum_gap (D := positiveLevels L) (s := 2) (mem_filter.mpr ⟨h, by norm_num⟩)
  have he : (positiveLevels L).filter (· ≤ 2) = positiveLevels L :=
    filter_true_of_mem fun t ht => hle t (mem_filter.mp ht).1
  rwa [he] at hs

lemma step_formula {x y : ℝ} (h : x ≤ y) (t w : ℝ) :
    w * (step t x * step t y) =
    w + 2 * ((if t ≤ x then w else 0) - (if t ≤ y then w else 0)) := by
  unfold step
  by_cases hx : t ≤ x
  · simp [hx, hx.trans h]
  · by_cases hy : t ≤ y <;> simp [hx, hy]
    ring

lemma step_mean_le {L : Finset ℝ} (h : 2 ∈ L) (hle : ∀ t ∈ L, t ≤ 2)
    {x y : ℝ} (hx : x ∈ L) (hy : y ∈ L) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    (∑ t ∈ positiveLevels L, gap (positiveLevels L) t * (step t x * step t y)) =
    2 * (1 - |x - y|) := by
  simp_rw [step_formula hxy]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, partition h hle,
    initial hx hx0, initial hy (hx0.trans hxy), abs_of_nonpos (sub_nonpos.mpr hxy)]
  ring

lemma step_mean {L : Finset ℝ} (h : 2 ∈ L) (hle : ∀ t ∈ L, t ≤ 2)
    {x y : ℝ} (hx : offset x ∈ L) (hy : offset y ∈ L) :
    (∑ t ∈ positiveLevels L, gap (positiveLevels L) t *
      (step t (offset x) * step t (offset y))) = 2 * (1 - |offset x - offset y|) := by
  rcases le_total (offset x) (offset y) with hl | hl
  · exact step_mean_le h hle hx hy (offset_bounds x).1 hl
  · rw [abs_sub_comm]
    simp_rw [mul_comm (step _ (offset x)) (step _ (offset y))]
    exact step_mean_le h hle hy hx (offset_bounds y).1 hl

theorem average {L : Finset ℝ} (h : 2 ∈ L) (hle : ∀ t ∈ L, t ≤ 2)
    {x y : ℝ} (hx : offset x ∈ L) (hy : offset y ∈ L)
    (h₁ : x ≤ y) (h₂ : y ≤ x + 2) :
    (∑ t ∈ positiveLevels L, gap (positiveLevels L) t / 2 *
      (stripe t x * stripe t y)) = 1 - (y - x) := by
  rw [← orientation_shift h₁ h₂, ← mul_div_cancel_left₀ (1 - |offset x - offset y|)
    (by norm_num : (2 : ℝ) ≠ 0), ← step_mean h hle hx hy]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold stripe
  ring

/-- An exact convex combination for every energy pair in the band. -/
theorem interpolate (S : Finset ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ (T : Finset ℝ) (w : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      (∀ t ∈ T, 0 ≤ w t) ∧ (∑ t ∈ T, w t) = 1 ∧
      (∀ t s, u t s * u t s = 1) ∧ (∀ t s, v t s * v t s = 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ D →
        (∑ t ∈ T, w t * (u t x * v t y)) = (x - y) / D := by
  let f := fun x => offset (x / D)
  let g := fun y => offset (1 + y / D)
  let L := insert 2 (S.image f ∪ S.image g)
  have hL : 2 ∈ L := mem_insert_self _ _
  have hle : ∀ t ∈ L, t ≤ 2 := by
    intro t ht
    rcases mem_insert.mp ht with rfl | hi
    · exact le_rfl
    rcases mem_union.mp hi with hf | hg
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hf
      exact (offset_bounds _).2.le
    · obtain ⟨y, _, rfl⟩ := mem_image.mp hg
      exact (offset_bounds _).2.le
  refine ⟨positiveLevels L, fun t => gap (positiveLevels L) t / 2,
    fun t x => stripe t (x / D), fun t y => stripe t (1 + y / D),
    fun _ ht => (half_pos (gap_pos (mem_filter.mp ht).2)).le, ?_,
    fun t _ => stripe_sq t _, fun t _ => stripe_sq t _, ?_⟩
  · rw [← sum_div, partition hL hle]
    norm_num
  · intro x hx y hy hxy
    have ha : f x ∈ L := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem f hx))
    have hb : g y ∈ L := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem g hy))
    have h₁ := div_le_iff₀ hD |>.mpr (show x - y ≤ 1 * D by linarith [(abs_le.mp hxy).2])
    have h₂ := le_div_iff₀ hD |>.mpr (show -1 * D ≤ x - y by linarith [(abs_le.mp hxy).1])
    rw [sub_div] at h₁ h₂
    rw [average hL hle (x := x / D) (y := 1 + y / D) ha hb (by linarith) (by linarith)]
    ring

end Battery.Band
