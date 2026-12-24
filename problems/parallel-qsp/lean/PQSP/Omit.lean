import PQSP.Ranks
import PQSP.Enlarge

/-! Bound the sum of magnitudes of all single-deletion products. -/
noncomputable section
namespace PQSP.Exchange
open Finset

variable {ι : Type*} [DecidableEq ι]

lemma one_omitted {s : Finset ι} (d : ι → ℝ) (hp : ∀ i, 0 ≤ d i)
    {i : ι} (hi : i ∈ s) {r B : ℝ} (hr : 0 < r)
    (h : (∏ j ∈ s, d j) ≤ B)
    (h' : (∏ j ∈ s, max (d j) r) ≤ 2^(lower s d i).card * B) :
    (r/2) * (∏ j ∈ s.erase i, d j) ≤ B := by
  by_cases he : r/2 ≤ d i
  · rw [← mul_prod_erase s d hi] at h
    exact (mul_le_mul_of_nonneg_right he (prod_nonneg fun j _ => hp j)).trans h
  let w (j : ι) : ℝ := if d j ≤ d i then 2 else 1
  let t (j : ι) : ℝ := if j = i then r/2 else d j
  have h1 : ∏ j ∈ s, w j = 2^(lower s d i).card := by
    rw [← prod_const,lower,prod_filter]
  have h2 : ∏ j ∈ s, t j = r/2 * ∏ j ∈ s.erase i, d j := by
    rw [← mul_prod_erase s t hi, show t i = r/2 by simp [t]]
    exact congrArg (r/2 * ·) (prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(lower s d i).card by positivity)
  refine le_trans ?_ h'
  rw [← h1,← h2,← prod_mul_distrib]
  refine prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
  · unfold w t; split <;> split <;> have := hp j <;> positivity
  · by_cases hj : j = i
    · subst j
      simp only [w,t,le_refl,if_true]
      linarith [le_max_right (d i) r]
    · simp only [w,t,if_neg hj]
      split
      next hle => linarith [le_max_right (d j) r]
      next => rw [one_mul]; exact le_max_left _ _

lemma deletion {s : Finset ι} {z : ι → ℂ} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B) {x : ℝ} (hx : |x| ≤ 1)
    {i : ι} (hi : i ∈ s) :
    values z (s.erase i) x ≤
      (24*(s.card:ℝ)^2*B)*(1/((lower s (fun j => ‖(x:ℂ)-z j‖) i).card:ℝ)^2) := by
  let d (j : ι) := ‖(x:ℂ)-z j‖
  let j := (lower s d i).card
  let n := s.card
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  have hj : (0:ℝ) < j := rank_pos d hi
  have hj' : (j:ℝ) ≤ n := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  let q : ℝ := j/(n:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one hn).mpr hj'
  have he : (s.card:ℝ)*q = j := mul_div_cancel₀ _ hn.ne'
  have hi' := enlarged_bound h hx hq hq' he
  have h0 : 0 < q^2/12 := by positivity
  have h1 := one_omitted d (fun _ => norm_nonneg _) hi h0 (h x hx) hi'
  calc
    _ ≤ B/(q^2/12/2) := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h1)
    _ = (24*(n:ℝ)^2*B)*(1/(j:ℝ)^2) := by unfold q; field_simp; ring

theorem sum_deletions {s : Finset ι} {z : ι → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B) {x : ℝ} (hx : |x| ≤ 1) :
    (∑ i ∈ s, values z (s.erase i) x) ≤ 48*(s.card:ℝ)^2*B := by
  let d (j : ι) := ‖(x:ℂ)-z j‖
  have H := sum_le_sum (s := s) fun i hi => deletion h hx hi
  rw [← mul_sum] at H
  have ht : (∑ i ∈ s, 1/((lower s d i).card:ℝ)^2) ≤ 2 := by
    refine (rank_sum d s).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine H.trans ?_
  convert mul_le_mul_of_nonneg_left ht (show 0 ≤ 24*(s.card:ℝ)^2*B by positivity)
    using 1
  ring
end PQSP.Exchange
