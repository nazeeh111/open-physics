import Q733.CutWeights
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-! A direct count of the Pauli purity excesses on all triples
and all quadruples. The proofs allow a different cut for each word. -/
namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev Region := Finset Site
def regions (n : ℕ) := powersetCard n (univ : Region)
def excess {k : ℕ} (V : Frame k) (s : Region) : ℝ :=
  ∑ p : Label, if wt p ≠ 0 ∧ active p ⊆ s then alpha V p / ((k:ℝ)*k) else 0

lemma region_count (n : ℕ) (hn : n ≤ 7) (p : Label) :
    ((regions n).filter (fun s => active p ⊆ s)).card =
    Nat.choose (7-wt p) (7-n) := by
  have d : Fintype.card Site = 7 := Fintype.card_fin _
  have h : ((regions n).filter (fun s => active p ⊆ s)).card =
      (powersetCard (7-n) (active p)ᶜ).card := by
    refine card_bij (fun s _ => sᶜ) ?_ ?_ ?_
    · intro s hs
      obtain ⟨ht,hu⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨compl_subset_compl.mpr hu,
        by rw [card_compl, d, (mem_powersetCard.mp ht).2]⟩
    · exact fun _ _ _ _ h => compl_injective h
    · intro t ht
      obtain ⟨hx,hy⟩ := mem_powersetCard.mp ht
      have hh : active p ⊆ tᶜ := by
        apply compl_subset_compl.mp
        rwa [compl_compl]
      refine ⟨tᶜ,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hh⟩,
        compl_compl t⟩
      rw [card_compl,d,hy]
      omega
  rwa [card_powersetCard,card_compl,d,active_card] at h

lemma aggregate_excess {k : ℕ} (V : Frame k) (n : ℕ) (hn : n ≤ 7) :
    (∑ t ∈ regions n, excess V t) = ∑ p, if wt p = 0 then 0
    else (Nat.choose (7-wt p) (7-n):ℝ) * (alpha V p / ((k:ℝ)*k)) := by
  unfold excess
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases he : wt p = 0
  · simp [he]
  simp only [if_neg he,he,ne_eq,not_false_eq_true,true_and,ite_false]
  rw [← sum_filter,sum_const,region_count n hn,nsmul_eq_mul]

theorem three_count (X : Frame 1) :
    (∑ t ∈ regions 3, excess X t) = wordSum X := by
  rw [aggregate_excess X 3 (by decide)]
  simp only [wordSum,shell,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have h := bound p
  generalize wt p = n at *
  interval_cases n <;> norm_num [Nat.choose]

theorem four_count (V : Frame 3) :
    (∑ t ∈ regions 4, excess V t) = fourSum V / 9 := by
  rw [aggregate_excess V 4 (by decide)]
  rw [div_eq_mul_inv (fourSum V)]
  simp only [fourSum,shell,mul_sum,← sum_add_distrib]
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  have h := bound p
  generalize wt p = n at *
  interval_cases n <;> norm_num [Nat.choose] <;> ring

lemma positive_excess {k : ℕ} (V : Frame k) (t : Region) : 0 ≤ excess V t := by
  apply sum_nonneg
  intro p _
  split
  · exact div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact le_rfl

lemma cut_count_lt {k : ℕ} (V : Frame k) (n : ℕ) (c : ℝ) (h : n = 3 ∨ n = 4) :
    (35 - (((regions n).filter (fun t => excess V t < c)).card:ℝ))*c ≤
      ∑ t ∈ regions n, excess V t := by
  have hc : (regions n).card = 35 := by
    rw [regions,card_powersetCard,card_univ,Fintype.card_fin]
    rcases h with rfl | rfl <;> decide
  have e (t : Region) (_ : t ∈ regions n) :
      c - (if excess V t < c then c else 0) ≤ excess V t := by
    split
    · rw [sub_self]
      exact positive_excess V t
    next hc => simpa only [sub_zero] using le_of_not_gt hc
  have u := sum_le_sum e
  rw [sum_sub_distrib, sum_const,hc, ← sum_filter, sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at u
  rw [sub_mul]
  norm_num at u
  exact sub_le_iff_le_add.mpr u

theorem word_good_cut {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hv : Vᴴ * V = 1) (hj : Jᴴ * J = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (hm : (4*shell V 1 + 2*shell V 2)/9 < 1411/1000) :
    1 ≤ ((regions 3).filter (fun t => excess (V * J) t < 1/3)).card := by
  have a := cut_count_lt (V * J) 3 (1/3) (Or.inl rfl)
  rw [three_count] at a
  by_contra! hf
  have u : ((regions 3).filter (fun t => excess (V * J) t < 1/3)).card = 0 := by omega
  rw [u,Nat.cast_zero] at a
  linarith only [a,word_threshold hv hj h hm]

theorem encoder_good_cuts {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (ha : shell V 1 / 9 < 135405/1000000)
    (hm : (4*shell V 1 + 2*shell V 2)/9 < 1411/1000) :
    2 ≤ ((regions 4).filter (fun t => excess V t < 1/3)).card := by
  have a := cut_count_lt V 4 (1/3) (Or.inr rfl)
  rw [four_count] at a
  by_contra! hf
  have u : (((regions 4).filter (fun t => excess V t < 1/3)).card:ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ hf
  linarith only [a,four_threshold hv h ha hm,u]

theorem pure_word_cuts {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hv : Vᴴ * V = 1) (hj : Jᴴ * J = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (ha : shell V 1 = 0) (hb : shell V 2 = 0) :
    7 ≤ ((regions 3).filter (fun t => excess (V * J) t < 1/4)).card := by
  have a := cut_count_lt (V * J) 3 (1/4) (Or.inl rfl)
  rw [three_count] at a
  by_contra! hf
  have u : (((regions 3).filter (fun t => excess (V * J) t < 1/4)).card:ℝ) ≤ 6 := by
    exact_mod_cast Nat.le_of_lt_succ hf
  linarith only [a,pure_word_estimate hv hj h ha hb,u]

theorem pure_encoder_cuts {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (ha : shell V 1 = 0) (hb : shell V 2 = 0)
    (hs : mean V (spinMap (proj V)) = 0) :
    8 ≤ ((regions 4).filter (fun t => excess V t < 3/13)).card := by
  have a := cut_count_lt V 4 (3/13) (Or.inr rfl)
  rw [four_count] at a
  by_contra! hf
  have u : (((regions 4).filter (fun t => excess V t < 3/13)).card:ℝ) ≤ 7 := by
    exact_mod_cast Nat.le_of_lt_succ hf
  linarith only [a,four_pure hv h ha hb hs,u]

end
end Q733.Binary
