import Battery.PositiveConnected
import Mathlib.Analysis.Normed.Module.Basic

/-!
# A finite reduction from local loads to disjoint families

Choose an inclusion-maximal disjoint family among the remaining supports.
Subtract its smallest weight from each member. Every remaining support
meets a chosen support, so the upper bound for its total overlapping weight
decreases by at least the same amount. Each step deletes an index, including
when that minimum is zero. No rounding of the original real weights is needed.
-/

noncomputable section
open Finset

namespace Battery.Greedy

variable {J ι E : Type*} [DecidableEq ι]

theorem maximal (U : J → Finset ι) (S : Finset J) (hn : ∀ j ∈ S, (U j).Nonempty) :
    ∃ M ⊆ S, (M : Set J).PairwiseDisjoint U ∧
      ∀ j ∈ S, ∃ l ∈ M, ¬ Disjoint (U j) (U l) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.refl _, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M, hm, hd, hc⟩ := ih fun j hj => hn j (mem_insert_of_mem hj)
    by_cases ht : ∃ l ∈ M, ¬ Disjoint (U i) (U l)
    · refine ⟨M, hm.trans (subset_insert _ _), hd, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ht
      · exact hc j hj
    · have he : ∀ j ∈ M, Disjoint (U i) (U j) := fun j hj => by
        by_contra h
        exact ht ⟨j, hj, h⟩
      refine ⟨insert i M, insert_subset_insert i hm, ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with hai | haM <;> rcases mem_insert.mp hb with hbi | hbM
        · exact (hab (hai.trans hbi.symm)).elim
        · rw [hai]
          exact he _ hbM
        · rw [hbi]
          exact (he _ haM).symm
        · exact hd haM hbM hab
      · intro j hj
        rcases mem_insert.mp hj with heq | hj
        · subst j
          refine ⟨i, mem_insert_self _ _, ?_⟩
          obtain ⟨a, ha⟩ := hn i (mem_insert_self _ _)
          exact not_disjoint_iff.mpr ⟨a, ha, ha⟩
        · obtain ⟨l, hl, ho⟩ := hc j hj
          exact ⟨l, mem_insert_of_mem hl, ho⟩

theorem incidence (U : J → Finset ι) (S : Finset J) (w : J → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) {g : ℝ}
    (hg : ∀ i, (∑ j ∈ S with i ∈ U j, w j) ≤ g) (Y : Finset ι) :
    (∑ j ∈ S with ¬ Disjoint Y (U j), w j) ≤ Y.card * g := by
  have hn : ∀ j ∈ S, ∀ i, 0 ≤ (if i ∈ U j then w j else 0) := by
    intro j hj i
    split
    · exact hw j hj
    · exact le_rfl
  rw [sum_filter]
  calc
    _ ≤ ∑ j ∈ S, ∑ i ∈ Y, if i ∈ U j then w j else 0 := by
      refine sum_le_sum fun j hj => ?_
      split
      · rename_i hd
        obtain ⟨i, hit, hij⟩ := not_disjoint_iff.mp hd
        have high := single_le_sum (f := fun x => if x ∈ U j then w j else 0)
          (fun x _ => hn j hj x) hit
        simpa only [if_pos hij] using high
      · exact sum_nonneg (fun x _ => hn j hj x)
    _ = ∑ i ∈ Y, ∑ j ∈ S, if i ∈ U j then w j else 0 := sum_comm
    _ ≤ ∑ _ ∈ Y, g := sum_le_sum fun i _ => by rw [← sum_filter]; exact hg i
    _ = _ := by simp

theorem unit_load (U : J → Finset ι) (w : J → ℝ) (hw : ∀ j, w j ≤ 1)
    {M : Finset J} (hM : (M : Set J).PairwiseDisjoint U) (i : ι) :
    (∑ j ∈ M with i ∈ U j, w j) ≤ 1 := by
  rcases (M.filter fun j => i ∈ U j).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · rw [he, sum_empty]
    exact zero_le_one
  · rw [sum_eq_single_of_mem j hj]
    · exact hw j
    · intro l hl hne
      exact ((disjoint_left.mp (hM (mem_filter.mp hl).1 (mem_filter.mp hj).1 hne))
        (mem_filter.mp hl).2 (mem_filter.mp hj).2).elim

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any norm bound on disjoint subfamilies extends to real weights with
a factor equal to the largest weight meeting one support. -/
theorem weighted (U : J → Finset ι) (X : J → E) {B : ℝ} (hb : 0 ≤ B)
    (hmatch : ∀ M : Finset J, (M : Set J).PairwiseDisjoint U → ‖∑ j ∈ M, X j‖ ≤ B)
    (S : Finset J) (hne : ∀ j ∈ S, (U j).Nonempty)
    (w : J → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j)
    {D : ℝ} (hd : 0 ≤ D)
    (ho : ∀ j ∈ S, (∑ l ∈ S with ¬ Disjoint (U j) (U l), w l) ≤ D) :
    ‖∑ j ∈ S, w j • X j‖ ≤ D * B := by
  classical
  induction S using Finset.strongInductionOn generalizing w D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · rw [h, sum_empty, norm_zero]
      exact mul_nonneg hd hb
    obtain ⟨M, hm, hv, hc⟩ := maximal U S hne
    obtain ⟨l, hl, -⟩ := hc j hj
    obtain ⟨i, hi, hmin⟩ := exists_min_image M w ⟨l, hl⟩
    let a := fun b => if b ∈ M then w i else 0
    let v := fun b => w b - a b
    have hdlt := hw i (hm hi)
    have ha : ∀ b, 0 ≤ a b := by
      intro b
      unfold a
      split
      · exact hdlt
      · exact le_rfl
    have hpos : ∀ b ∈ S, 0 ≤ v b := by
      intro b hbs
      refine sub_nonneg.mpr ?_
      unfold a
      split
      · exact hmin b ‹_›
      · exact hw b hbs
    have hred : ∀ b ∈ S, (∑ c ∈ S with ¬ Disjoint (U b) (U c), v c) ≤ D - w i := by
      intro b hbs
      obtain ⟨c, hcm, hc'⟩ := hc b hbs
      have hlow : w i ≤ ∑ c ∈ S with ¬ Disjoint (U b) (U c), a c := by
        have hh : a c = w i := if_pos hcm
        exact hh.ge.trans (single_le_sum (fun l _ => ha l) (mem_filter.mpr ⟨hm hcm, hc'⟩))
      unfold v
      rw [sum_sub_distrib]
      exact sub_le_sub (ho b hbs) hlow
    have hd' : 0 ≤ D - w i :=
      (sum_nonneg fun _ h => hpos _ (mem_filter.mp h).1).trans (hred j hj)
    have hbound : ‖∑ b ∈ S.erase i, v b • X b‖ ≤ (D - w i) * B := by
      refine ih (S.erase i) (erase_ssubset (hm hi)) (fun b h => hne b (mem_of_mem_erase h))
        v (fun b h => hpos b (mem_of_mem_erase h)) hd' ?_
      intro b hb'
      refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hred b (mem_of_mem_erase hb'))
      · exact filter_subset_filter _ (erase_subset i S)
      · exact fun _ h _ => hpos _ (mem_filter.mp h).1
    have ha_sum : (∑ b ∈ S, a b • X b) = w i • ∑ b ∈ M, X b := by
      simp only [a, ite_smul, zero_smul]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hm, smul_sum]
    have heq : (∑ b ∈ S, w b • X b) =
        (∑ b ∈ S.erase i, v b • X b) + w i • ∑ b ∈ M, X b := by
      have hzero : v i • X i = 0 := by simp [v, a, hi]
      have hh : (∑ b ∈ S.erase i, v b • X b) = ∑ b ∈ S, v b • X b := by
        simpa only [hzero, add_zero] using sum_erase_add S (fun b => v b • X b) (hm hi)
      rw [hh, ← ha_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← add_smul, show v b + a b = w b from sub_add_cancel _ _]
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdlt]
    exact (add_le_add hbound (mul_le_mul_of_nonneg_left (hmatch M hv) hdlt)).trans_eq (by ring)

end Battery.Greedy
