import Tradeoffs.Transfers

/-! The discrete envelope in the few-location bound. The bin is
numbered j+1 in the paper. The charges here have been multiplied by k. -/

noncomputable section
open Finset
namespace Tradeoffs

def boundaryRate (a j : ℕ) : ℝ :=
  max ((j:ℝ)/2) (if a ≤ j then (a:ℝ) else 0)

def boundaryGain (a j : ℕ) : ℝ :=
  if a ≤ j then (a:ℝ)^2 - (max 0 (2*a-(j:ℝ)))^2 else 0

private theorem before_gain {a j : ℕ} (hj : j ≤ a) : boundaryGain a j = 0 := by
  rcases hj.eq_or_lt with h|h
  · subst j
    simp only [boundaryGain, le_refl, if_true]
    have hp : (0:ℝ) ≤ a := by positivity
    rw [max_eq_right (by linarith : (0:ℝ) ≤ 2*a-(a:ℝ))]
    ring
  · exact if_neg (not_le.mpr h)

private theorem boundary_step (a j : ℕ) :
    4*boundaryRate a j ≤
      ((↑(j+1:ℕ):ℝ)^2 + boundaryGain a (j+1)) - ((j:ℝ)^2 + boundaryGain a j) := by
  have hp : (0:ℝ) ≤ j := by positivity
  rcases le_or_gt a j with h|h
  · rw [boundaryRate, if_pos h, boundaryGain, if_pos (h.trans (Nat.le_succ j)),
        boundaryGain, if_pos h, Nat.cast_add, Nat.cast_one]
    rcases le_or_gt (2*a) j with hy|hy
    · have hs : 2*(a:ℝ) ≤ j := by exact_mod_cast hy
      rw [max_eq_left (by linarith : (a:ℝ) ≤ j/2),
          max_eq_left (by linarith : 2*(a:ℝ)-((j:ℝ)+1) ≤ 0),
          max_eq_left (by linarith : 2*(a:ℝ)-(j:ℝ) ≤ 0)]
      linarith
    · have h' : j+1 ≤ 2*a := hy
      have hs : (j:ℝ)+1 ≤ 2*(a:ℝ) := by exact_mod_cast h'
      rw [max_eq_right (by linarith : (j:ℝ)/2 ≤ a),
          max_eq_right (by linarith : (0:ℝ) ≤ 2*a-((j:ℝ)+1)),
          max_eq_right (by linarith : (0:ℝ) ≤ 2*a-(j:ℝ))]
      linarith
  · rw [before_gain (j := j+1) (a := a) h,before_gain h.le,
        boundaryRate,if_neg (not_le.mpr h), max_eq_left (by positivity : 0 ≤ (j:ℝ)/2),
        Nat.cast_add,Nat.cast_one]
    linarith

theorem gain_third (a j : ℕ) : boundaryGain a j ≤ (j:ℝ)^2 / 3 := by
  unfold boundaryGain
  split
  · rcases le_total 0 (2*(a:ℝ)-j) with ht|ht
    · rw [max_eq_right ht]
      nlinarith [sq_nonneg (3*(a:ℝ)-2*j)]
    · rw [max_eq_left ht]
      have h : 0 ≤ (a:ℝ) := by positivity
      nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-2*a by linarith) (show 0 ≤ (j:ℝ)+2*a by positivity)]
  · positivity

theorem gain_half (a b k : ℕ) (hb : b ≤ k) :
    boundaryGain a b + boundaryGain b k ≤ (k:ℝ)^2/2 := by
  have h₁ := gain_third a b
  have he : boundaryGain b k = (b:ℝ)^2 - (max 0 (2*b-(k:ℝ)))^2 := by
    simp only [boundaryGain, if_pos hb]
  rw [he]
  rcases le_total 0 (2*(b:ℝ)-k) with ht|ht
  · rw [max_eq_right ht]
    nlinarith [sq_nonneg (4*(b:ℝ)-3*k)]
  · rw [max_eq_left ht]
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-2*b by linarith) (show 0 ≤ (k:ℝ)+2*b by positivity)]

private def budget (a b j : ℕ) : ℝ :=
  (j:ℝ)^2 + boundaryGain a (min j b) + boundaryGain b j

private theorem rate_step (a b j : ℕ) (hab : a ≤ b) :
    4 * max (boundaryRate a j) (boundaryRate b j) ≤ budget a b (j+1) - budget a b j := by
  by_cases h : b ≤ j
  · have he : boundaryRate a j ≤ boundaryRate b j := by
      rw [boundaryRate, if_pos (hab.trans h),boundaryRate,if_pos h]
      exact max_le_max le_rfl (by exact_mod_cast hab)
    rw [max_eq_right he, budget, budget, min_eq_right (h.trans (Nat.le_succ j)),min_eq_right h]
    linarith [boundary_step b j]
  · have ht : j < b := lt_of_not_ge h
    have he : boundaryRate b j ≤ boundaryRate a j := by
      rw [boundaryRate, if_neg h, max_eq_left (by positivity : 0 ≤ (j:ℝ)/2)]
      exact le_max_left _ _
    rw [max_eq_left he,budget,budget,min_eq_left (Nat.succ_le_of_lt ht),min_eq_left ht.le,
        before_gain (Nat.succ_le_of_lt ht),before_gain ht.le]
    linarith [boundary_step a j]

theorem two_boundaries {a b k : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    (∑ j ∈ range k, max (boundaryRate a j) (boundaryRate b j)) ≤ 3*(k:ℝ)^2/8 := by
  have h := sum_le_sum (s := range k) (fun j _ => rate_step a b j hab)
  rw [← mul_sum, sum_range_sub] at h
  have zero : budget a b 0 = 0 := by
    rw [budget, min_eq_left (Nat.zero_le b), before_gain (Nat.zero_le a),
        before_gain (Nat.zero_le b)]
    norm_num
  rw [zero,budget,min_eq_right hb] at h
  linarith [gain_half a b k hb]

theorem one_boundary {a k : ℕ} : (∑ j ∈ range k, boundaryRate a j) ≤ (k:ℝ)^2/3 := by
  let F (j : ℕ) := (j:ℝ)^2 + boundaryGain a j
  have h : (∑ j ∈ range k, 4 * boundaryRate a j) ≤
      ∑ j ∈ range k, (F (j+1)-F j) := sum_le_sum (fun j _ => boundary_step a j)
  rw [← mul_sum, sum_range_sub] at h
  have hz : F 0 = 0 := by simp [F, before_gain (Nat.zero_le a)]
  rw [hz] at h
  dsimp [F] at h
  linarith [gain_third a k]

end Tradeoffs
