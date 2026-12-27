import Tradeoffs.Transfers

/-! A dual lower bound for arbitrary allocations tested at two probes.
Here x i and y i are real log contributions at the probes. Each
bin can use whichever total is larger. -/

noncomputable section
open Finset
namespace Tradeoffs

variable {ι : Type*}

def probeCredit (x y c : ℝ) : ℝ :=
  min (max x y) (min x y + c)

private theorem probe_major (x y : ι → ℝ) (c : ℝ) (s : Finset ι)
    (hc : 0 ≤ c) (h : (s.filter (fun i => x i < y i)).card ≤ s.card / 2) :
    ∑ i ∈ s, probeCredit (x i) (y i) c ≤
      (∑ i ∈ s, x i) + ↑(s.card / 2) * c := by
  calc
    _ ≤ ∑ i ∈ s, (x i + if x i < y i then c else 0) := by
      apply sum_le_sum
      intro i _
      unfold probeCredit
      by_cases hi : x i < y i
      · rw [if_pos hi, min_eq_left hi.le]
        exact min_le_right _ _
      · rw [if_neg hi, add_zero, max_eq_left (le_of_not_gt hi)]
        exact min_le_left _ _
    _ = (∑ i ∈ s, x i) + ((s.filter (fun i => x i < y i)).card : ℝ) * c := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hc

theorem probe_one (x y : ι → ℝ) (c : ℝ) (s : Finset ι) (hc : 0 ≤ c) :
    ∑ i ∈ s, probeCredit (x i) (y i) c ≤
      max (∑ i ∈ s, x i) (∑ i ∈ s, y i) + ↑(s.card / 2) * c := by
  by_cases h : (s.filter (fun i => x i < y i)).card ≤ s.card / 2
  · exact le_trans (probe_major x y c s hc h)
      (add_le_add_right (le_max_left _ _) _)
  have hn : (s.filter (fun i => y i < x i)).card ≤ s.card / 2 := by
    have hle : (s.filter (fun i => y i < x i)).card ≤
        (s.filter (fun i => ¬x i < y i)).card := by
      apply card_le_card
      intro i hi
      rcases mem_filter.mp hi with ⟨hi, hy⟩
      exact mem_filter.mpr ⟨hi,not_lt_of_ge hy.le⟩
    have eq := filter_card_add_filter_neg_card_eq_card (s := s) (fun i => x i < y i)
    omega
  have symm : ∀ i, probeCredit (x i) (y i) c = probeCredit (y i) (x i) c := by
    intro i
    unfold probeCredit
    rw [max_comm (x i),min_comm (x i)]
  simp_rw [symm]
  exact le_trans (probe_major y x c s hc hn)
    (add_le_add_right (le_max_right _ _) _)

variable {κ : Type*} [Fintype κ] [Fintype ι]

/-- A partition covers every object exactly once. Bin sizes can vary. -/
theorem probe_dual (x y : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (B : κ → Finset ι)
    (hp : ∀ i, ∃! j, i ∈ B j) :
    ∑ i, probeCredit (x i) (y i) c ≤
      (∑ j, max (∑ i ∈ B j, x i) (∑ i ∈ B j, y i)) +
          ↑(∑ j, (B j).card / 2) * c := by
  classical
  have covers (f : ι → ℝ) : ∑ j, ∑ i ∈ B j, f i = ∑ i, f i := by
    have repr (j : κ) : ∑ i ∈ B j, f i =
        ∑ i, if i ∈ B j then f i else 0 := by rw [← sum_filter]; simp
    simp_rw [repr]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    obtain ⟨j,hj,uniq⟩ := hp i
    rw [sum_eq_single j]
    · rw [if_pos hj]
    · intro k _ ne
      exact if_neg (fun h => ne (uniq k h))
    · simp
  have h := sum_le_sum (s := univ) fun j _ => probe_one x y c (B j) hc
  rw [covers (fun i => probeCredit (x i) (y i) c),sum_add_distrib,← sum_mul] at h
  simpa only [Nat.cast_sum] using h

/-- T consists of the objects with the largest endpoint log ratios.
The threshold c may equal a ratio on either side of the cut. -/
theorem probe_sorted [DecidableEq ι] (x y : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (B : κ → Finset ι) (hp : ∀ i, ∃! j, i ∈ B j)
    (T : Finset ι) (ht : ∑ j, (B j).card / 2 ≤ T.card)
    (lo : ∀ i ∈ T, c ≤ |x i - y i|)
    (hi : ∀ i ∉ T, |x i - y i| ≤ c) :
    (∑ i, if i ∈ T then min (x i) (y i) else max (x i) (y i)) ≤
      ∑ j, max (∑ i ∈ B j, x i) (∑ i ∈ B j, y i) := by
  have t : ∀ i, probeCredit (x i) (y i) c =
      (if i ∈ T then min (x i) (y i) else max (x i) (y i)) +
      (if i ∈ T then c else 0) := by
    intro i
    have e : max (x i) (y i) = min (x i) (y i) + |x i - y i| := by
      rcases le_total (x i) (y i) with h|h
      · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    unfold probeCredit
    by_cases h : i ∈ T
    · simp only [if_pos h]
      exact min_eq_right (by linarith only [e,lo i h])
    · simp only [if_neg h,add_zero]
      exact min_eq_left (by linarith only [e,hi i h])
  have h := probe_dual x y c hc B hp
  simp_rw [t] at h
  have hsum : (∑ i, if i ∈ T then c else 0) = (T.card : ℝ) * c := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib,hsum] at h
  have cut : (↑(∑ j, (B j).card / 2) : ℝ) * c ≤ (T.card : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc
  linarith only [h,cut]

/-- The endpoint charge for a quadratic object pair can be paid at
the middle probe or at one of the two oriented endpoints. -/
theorem probe_pair (u v d e : ℝ)
    (h : u*v < 0 → |u-v| ≤ |d-e|) :
    max u 0 + max v 0 ≤ max 0 (u+v+|d-e|) := by
  rcases le_total u 0 with hu|hu <;> rcases le_total v 0 with hv|hv
  · rw [max_eq_right hu,max_eq_right hv,zero_add]
    exact le_max_left _ _
  · rw [max_eq_right hu,max_eq_left hv,zero_add]
    rcases hv.eq_or_lt with hv|hv
    · rw [← hv]
      exact le_max_left _ _
    apply le_trans _ (le_max_right _ _)
    rcases hu.eq_or_lt with hu|hu
    · linarith [abs_nonneg (d-e)]
    have hh := h (mul_neg_of_neg_of_pos hu hv)
    linarith [neg_le_abs (u-v)]
  · rw [max_eq_left hu,max_eq_right hv,add_zero]
    rcases hu.eq_or_lt with hu|hu
    · rw [← hu]
      exact le_max_left _ _
    apply le_trans _ (le_max_right _ _)
    rcases hv.eq_or_lt with hv|hv
    · linarith [abs_nonneg (d-e)]
    have hh := h (mul_neg_of_pos_of_neg hu hv)
    linarith [le_abs_self (u-v)]
  · rw [max_eq_left hu,max_eq_left hv]
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_right _ _)

end Tradeoffs
