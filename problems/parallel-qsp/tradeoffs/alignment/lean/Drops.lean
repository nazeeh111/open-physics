import Profiles

/-!
# Reducing to the two canonical forms

The drops give a probability vector after assigning the unused span
to index zero. Its mean is at most the total S. A supporting affine
function majorizes a linear test of every shifted prefix. This direct
finite argument replaces the appeal to extreme points.
-/

noncomputable section
open Finset
namespace Alignment

def drops (k : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1-f 0+f (k-1)
  | j+1 => f j-f (j+1)

def score (k : ℕ) (w f : ℕ → ℝ) : ℝ := ∑ i ∈ range k, w i * f i

variable {k a b : ℕ} {S C : ℝ} {f : ℕ → ℝ}

theorem drops_nonneg (hf : Ordered k f) (j : ℕ) (hj : j < k) : 0 ≤ drops k f j := by
  cases j with
  | zero =>
    rw [drops]
    have h := (hf.2 0 (k-1) (by omega) (by omega)).2
    linarith only [h]
  | succ i =>
    rw [drops]
    exact sub_nonneg.mpr (hf.2 i (i+1) (by omega) hj).1

theorem drops_sum (hk : 0 < k) (f : ℕ → ℝ) : ∑ j ∈ range k, drops k f j = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sum_range_succ']
  simp only [drops,Nat.succ_sub_one,sum_range_sub']
  ring

theorem drops_prefix (f : ℕ → ℝ) (i : ℕ) (hi : i < k) :
    ∑ j ∈ range k, drops k f j * mark j i = f i - f (k-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let g (j : ℕ) := if i ≤ j then f j else f i
  have e : ∀ j ∈ range n, drops (n+1) f (j+1) * mark (j+1) i = g j - g (j+1) := by
    intro j _
    unfold g mark
    rw [drops]
    rcases le_or_gt i j with h|h
    · rw [if_pos (by omega : i < j+1), if_pos h, if_pos (by omega : i ≤ j+1), mul_one]
    rw [if_neg (by omega : ¬ i < j+1), if_neg (by omega : ¬ i ≤ j), mul_zero]
    rcases eq_or_lt_of_le (show j+1 ≤ i by omega) with h'|h'
    · rw [h', if_pos le_rfl, sub_self]
    · rw [if_neg (by omega : ¬ i ≤ j+1), sub_self]
  have u : g 0 = f i := by
    unfold g
    split
    · have : i = 0 := by omega
      rw [this]
    · rfl
  have v : g n = f n := if_pos (by omega)
  rw [sum_range_succ',sum_congr rfl e,sum_range_sub',u,v]
  simp [mark]

theorem drops_moment (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range k, drops k f j * (j:ℝ) = total k f - k*f (k-1) := by
  calc
    _ = ∑ j ∈ range k, ∑ i ∈ range k, drops k f j * mark j i := by
      refine sum_congr rfl ?_
      intro j hj
      rw [← mul_sum,mark_sum (mem_range.mp hj).le]
    _ = ∑ i ∈ range k, (f i - f (k-1)) := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => drops_prefix f i (mem_range.mp hi)
    _ = _ := by rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,total]

theorem drops_repr (hk : 0 < k) (hS : total k f = S) (i : ℕ) (hi : i < k) :
    ∑ j ∈ range k, drops k f j * step k S j i = f i := by
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold step
  simp_rw [mul_add, mul_div_assoc', mul_sub, div_eq_mul_inv]
  rw [sum_add_distrib,drops_prefix f i hi,← sum_mul, sum_sub_distrib,
    ← sum_mul, drops_sum hk, drops_moment, hS]
  field_simp

theorem drops_score (hk : 0 < k) (hS : total k f = S) (w : ℕ → ℝ) :
    ∑ j ∈ range k, drops k f j * score k w (step k S j) = score k w f := by
  unfold score
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  simp_rw [mul_left_comm (drops k f _) (w i),← mul_sum]
  rw [drops_repr hk hS i (mem_range.mp hi)]

theorem blend_point (k : ℕ) (ha : (a:ℝ) ≤ S) (hb : S < b) (i : ℕ) :
    ((b:ℝ)-S)*step k S a i + (S-a)*step k S b i =
      ((b:ℝ)-a)*terrace S a b i := by
  have h := sub_pos.mpr (lt_of_le_of_lt ha hb)
  have u : ((b:ℝ)-a) * level S a b = S-a := by
    unfold level
    field_simp
  rw [terrace_expand S (indices ha hb).le, mul_add,
    mul_left_comm ((b:ℝ)-a) (mark b i - mark a i), u]
  unfold step
  ring

theorem blend_score (k : ℕ) (ha : (a:ℝ) ≤ S) (hb : S < b) (w : ℕ → ℝ) :
    ((b:ℝ)-S)*score k w (step k S a) + (S-a)*score k w (step k S b) =
      ((b:ℝ)-a)*score k w (terrace S a b) := by
  unfold score
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_left_comm _ (w i), mul_left_comm (S-a) (w i),
    ← mul_add, blend_point k ha hb i, mul_left_comm (w i)]

/-- Upper control on every low index and on every two-index
blend yields one affine majorant of nonnegative slope. -/
theorem affine_majorant (hk : 0 < k) (hS : 0 ≤ S) (L : ℕ → ℝ)
    (low : ∀ j < k, (j:ℝ) ≤ S → L j ≤ C)
    (mix : ∀ a b : ℕ, (a:ℝ) ≤ S → S < b → b < k →
      ((b:ℝ)-S)*L a + (S-a)*L b ≤ ((b:ℝ)-a)*C) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ j < k, L j ≤ C + u*((j:ℝ)-S) := by
  let slope (j : ℕ) : ℝ := if S < j then (L j-C)/((j:ℝ)-S) else 0
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range k) slope (nonempty_range_iff.mpr hk.ne')
  have nonneg := hmax 0 (mem_range.mpr hk)
  have e : slope 0 = 0 := by simp [slope,not_lt.mpr hS]
  rw [e] at nonneg
  refine ⟨slope b,nonneg,?_⟩
  intro j hj
  rcases lt_or_ge S (j:ℝ) with a|a
  · have v := hmax j (mem_range.mpr hj)
    have y : slope j = (L j-C)/((j:ℝ)-S) := if_pos a
    rw [y] at v
    linarith only [(div_le_iff₀ (sub_pos.mpr a)).mp v]
  · unfold slope
    split
    next b' =>
      suffices L j-C ≤ (L b-C)/((b:ℝ)-S)*((j:ℝ)-S) by linarith only [this]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sub_pos.mpr b')).mpr
      linarith only [mix j b a b' (mem_range.mp hb)]
    next => simpa using low j hj a

theorem canonical_support (hk : 0 < k) (hf : Ordered k f) (hS : total k f = S)
    (w : ℕ → ℝ) (h : ∀ v, Canonical k S v → score k w v ≤ C) :
    score k w f ≤ C := by
  have s0 := (total_nonneg hf).trans hS.le
  obtain ⟨u,hu,hbound⟩ := affine_majorant hk s0 (fun j => score k w (step k S j))
    (fun j hj a => h _ (Or.inl ⟨j,hj.le,a,rfl⟩))
    (fun a b ha hb hb' => by
      rw [blend_score k ha hb w]
      exact mul_le_mul_of_nonneg_left (h _ (Or.inr ⟨a,b,ha,hb,hb'.le,rfl⟩))
        (sub_nonneg.mpr (ha.trans hb.le)))
  have u0 := hf.1 (k-1) (by omega)
  have r : ∑ j ∈ range k, drops k f j * (C + u*((j:ℝ)-S)) =
      C-u*(k*f (k-1)) := by
    simp_rw [mul_add, mul_left_comm (drops k f _) u, mul_sub (drops k f _)]
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib, ← sum_mul,
      drops_moment, drops_sum hk, hS]
    ring
  rw [← drops_score hk hS w]
  refine le_trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (hbound j (mem_range.mp hj)) (drops_nonneg hf j (mem_range.mp hj))) ?_
  rw [r]
  exact sub_le_self _ (mul_nonneg hu (mul_nonneg (Nat.cast_nonneg k) u0))

end Alignment
