import Battery.Fractional
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# The weighted fractional matching comparison

This is the rank-k estimate of Füredi, Kahn and Seymour, using the
large-coordinate and local-ratio method of Chan and Lau. Wang applied
this estimate to the battery problem. The proof below works directly
on supports of size at most k, including repeated labels.
-/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Fractional

variable {J ι E : Type*} [DecidableEq ι] [DecidableEq J]

def factor (k : ℝ) := k - 1 + 1 / k

theorem factor_nonneg {k : ℝ} (hk : 1 ≤ k) : 0 ≤ factor k :=
  add_nonneg (sub_nonneg.mpr hk) (div_nonneg zero_le_one (zero_le_one.trans hk))

theorem factor_le {k : ℝ} (hk : 1 ≤ k) : factor k ≤ k := by
  have hp := zero_lt_one.trans_le hk
  have h : 1 / k ≤ 1 := (div_le_iff₀ hp).mpr (by simpa)
  unfold factor
  linarith

theorem erase_valid {S : Finset J} {U : J → Finset ι} {x : J → ℝ}
    (h : x ∈ feasible U S) (i : J) : x ∈ feasible U (S.erase i) := by
  refine ⟨h.1, fun a => ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset i S))
    (fun j _ _ => h.1.1 j)).trans (h.2 a)

theorem neighborhood (U : J → Finset ι) (S : Finset J) {x : J → ℝ}
    (hx : x ∈ feasible U S) {k : ℝ} (hk : 1 ≤ k) (hu : ∀ j, ((U j).card : ℝ) ≤ k)
    {i : J} (hi : i ∈ S) (heavy : 1 ≤ k * x i) (hne : (U i).Nonempty) :
    (∑ j ∈ S with ¬ Disjoint (U i) (U j), x j) ≤ factor k := by
  have hn : 0 ≤ 1 - x i := sub_nonneg.mpr (hx.1.2 i)
  have hp : ∀ j, 0 ≤ x j := fun j => hx.1.1 j
  have hi' : ¬Disjoint (U i) (U i) := by
    obtain ⟨b, hb⟩ := hne
    exact not_disjoint_iff.mpr ⟨b,hb,hb⟩
  let V := fun j => U j ∩ U i
  have hc : ∀ a, (∑ j ∈ S.erase i with a ∈ V j, x j) ≤ 1 - x i := by
    intro a
    by_cases ha : a ∈ U i
    · have he : (S.erase i).filter (fun j => a ∈ V j) =
          (S.filter fun j => a ∈ U j).erase i := by
        ext j
        simp only [V, mem_inter, mem_erase, mem_filter, ha, and_true, and_assoc]
      rw [he, le_sub_iff_add_le, sum_erase_add _ x (mem_filter.mpr ⟨hi, ha⟩)]
      exact hx.2 a
    · have he : (S.erase i).filter (fun j => a ∈ V j) = ∅ := by
        ext j
        simp [V, ha]
      rwa [he, sum_empty]
  have he : ∀ j, Disjoint (U i) (V j) ↔ Disjoint (U i) (U j) := by
    intro j
    rw [disjoint_left, disjoint_left]
    exact ⟨fun h a hb ha => h hb (mem_inter.mpr ⟨ha,hb⟩),
      fun h _ hb ha => h hb (mem_inter.mp ha).1⟩
  have hb := Greedy.incidence V (S.erase i) x (fun j _ => hp j) hc (U i)
  simp only [he] at hb
  have hkp : 0 < k := zero_lt_one.trans_le hk
  have hiw : 1 / k ≤ x i := (div_le_iff₀ hkp).mpr (by rw [mul_comm]; exact heavy)
  rw [← sum_erase_add _ x (mem_filter.mpr ⟨hi, hi'⟩), ← filter_erase]
  calc
    _ ≤ k * (1 - x i) + x i :=
      add_le_add_right (hb.trans (mul_le_mul_of_nonneg_right (hu i) hn)) _
    _ = k - (k - 1) * x i := by ring
    _ ≤ k - (k - 1) * (1 / k) := sub_le_sub_left
      (mul_le_mul_of_nonneg_left hiw (sub_nonneg.mpr hk)) _
    _ = factor k := by unfold factor; field_simp; ring

/-- Charge a selected edge's payoff to every edge that blocks it. -/
def adjusted (U : J → Finset ι) (a : J → ℝ) (i j : J) : ℝ :=
  a j - if ¬Disjoint (U i) (U j) then a i else 0

theorem split_payoff (U : J → Finset ι) (S : Finset J) (a x : J → ℝ) {i : J}
    (hi : i ∈ S) (hne : (U i).Nonempty) :
    payoff S a x = payoff (S.erase i) (adjusted U a i) x +
      (∑ j ∈ S with ¬ Disjoint (U i) (U j), x j) * a i := by
  have hi' : ¬Disjoint (U i) (U i) := by
    obtain ⟨b, hb⟩ := hne
    exact not_disjoint_iff.mpr ⟨b,hb,hb⟩
  have he : payoff (S.erase i) (adjusted U a i) x = payoff S (adjusted U a i) x := by
    simpa only [payoff, adjusted, if_pos hi', sub_self, mul_zero, add_zero] using
      sum_erase_add S (fun j => x j * adjusted U a i j) hi
  rw [he, payoff, payoff, sum_mul, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [adjusted]
  split <;> ring

theorem restore (U : J → Finset ι) (S : Finset J) (a : J → ℝ)
    {i : J} (hi : i ∈ S) (ha : 0 ≤ a i)
    {M : Finset J} (hm : M ⊆ S.erase i) (hd : (M : Set J).PairwiseDisjoint U) :
    ∃ N ⊆ S, (N : Set J).PairwiseDisjoint U ∧
      (∑ j ∈ M, adjusted U a i j) + a i ≤ ∑ j ∈ N, a j := by
  have hh : M ⊆ S := hm.trans (erase_subset _ _)
  by_cases he : ∃ j ∈ M, ¬ Disjoint (U i) (U j)
  · obtain ⟨j, hj, hb⟩ := he
    refine ⟨M, hh, hd, ?_⟩
    unfold adjusted
    rw [sum_sub_distrib, ← sum_filter]
    have hl : a i ≤ ∑ _ ∈ M.filter (fun l => ¬ Disjoint (U i) (U l)), a i :=
      single_le_sum (fun _ _ => ha) (mem_filter.mpr ⟨hj, hb⟩)
    linarith
  · have hx : ∀ j ∈ M, Disjoint (U i) (U j) := fun j hj => by
      by_contra h
      exact he ⟨j, hj, h⟩
    refine ⟨insert i M, insert_subset hi hh, ?_, ?_⟩
    · intro b hb c hc hbc
      rcases mem_insert.mp hb with hbi | hbM <;> rcases mem_insert.mp hc with hci | hcM
      · exact (hbc (hbi.trans hci.symm)).elim
      · rw [hbi]
        exact hx _ hcM
      · rw [hci]
        exact (hx _ hbM).symm
      · exact hd hbM hcM hbc
    · have hiM : i ∉ M := fun h => (mem_erase.mp (hm h)).1 rfl
      have heq : (∑ j ∈ M, adjusted U a i j) = ∑ j ∈ M, a j := by
        exact sum_congr rfl fun j hj => by simp [adjusted, hx j hj]
      rw [heq, sum_insert hiM, add_comm]

variable [Fintype J] [Fintype ι]

/-- Weighted matching theorem on sets of size at most k. Payoffs may be negative. -/
theorem round (U : J → Finset ι) {k : ℝ} (hk : 1 ≤ k) (hu : ∀ j, ((U j).card : ℝ) ≤ k)
    (S : Finset J) (hne : ∀ j ∈ S, (U j).Nonempty)
    (a w : J → ℝ) (hw : w ∈ feasible U S) :
    ∃ M ⊆ S, (M : Set J).PairwiseDisjoint U ∧
      payoff S a w ≤ factor k * ∑ j ∈ M, a j := by
  induction S using Finset.strongInductionOn generalizing a w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Subset.refl _, by simp, by simp [payoff]⟩
    obtain ⟨x, hx, hv, i, hi, hi'⟩ := large U S a w hs hw hk hu
    have recurse := fun b : J → ℝ => ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hne j (mem_of_mem_erase hj)) b x (erase_valid hx i)
    by_cases hbad : x i * a i ≤ 0
    · obtain ⟨M, hm, hd, hr⟩ := recurse a
      refine ⟨M, hm.trans (erase_subset _ _), hd, hv.trans ?_⟩
      rw [payoff, ← sum_erase_add _ _ hi]
      exact (add_le_of_nonpos_right hbad).trans hr
    have hai := pos_of_mul_pos_right (lt_of_not_ge hbad) (show 0 ≤ x i from hx.1.1 i)
    have heavy : 1 ≤ k * x i :=
      hi'.resolve_left (fun hz => hbad (by rw [hz, zero_mul]))
    obtain ⟨M, hm, hd, hr⟩ := recurse (adjusted U a i)
    obtain ⟨N, hn, hd', hrest⟩ := restore U S a hi hai.le hm hd
    refine ⟨N, hn, hd', hv.trans ?_⟩
    rw [split_payoff U S a x hi (hne i hi)]
    have hb := neighborhood U S hx hk hu hi heavy (hne i hi)
    have ht := add_le_add hr (mul_le_mul_of_nonneg_right hb hai.le)
    rw [← mul_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hrest (factor_nonneg hk))

end Battery.Fractional
