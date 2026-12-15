import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset

/-!
# Disjoint families and their negative-activity partition function

All families are actual finite sets.  Different labels may have identical supports.
Empty supports are excluded in the positivity argument.
-/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Positive

variable {ι J : Type*} [DecidableEq ι]

/-- Disjoint families of labels in S whose supports lie inside V. -/
def packings (S : Finset J) (U : J → Finset ι) (V : Finset ι) : Finset (Finset J) :=
  S.powerset.filter fun M => (∀ j ∈ M, U j ⊆ V) ∧ (M : Set J).PairwiseDisjoint U

/-- Labels which fit in V and cover i. -/
def through (S : Finset J) (U : J → Finset ι) (V : Finset ι) (i : ι) : Finset J :=
  S.filter fun j => i ∈ U j ∧ U j ⊆ V

variable {S : Finset J} {U : J → Finset ι} {V : Finset ι} {M : Finset J} {i : ι} {j : J}

@[simp] theorem mem_packings :
    M ∈ packings S U V ↔ M ⊆ S ∧ (∀ j ∈ M, U j ⊆ V) ∧ (M : Set J).PairwiseDisjoint U := by
  simp only [packings, mem_filter, mem_powerset]

@[simp] theorem mem_through :
    j ∈ through S U V i ↔ j ∈ S ∧ i ∈ U j ∧ U j ⊆ V :=
  mem_filter

theorem packings_empty (hne : ∀ j ∈ S, (U j).Nonempty) :
    packings S U ∅ = {∅} := by
  ext M
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨hs, hv, -⟩ := mem_packings.mp h
    exact eq_empty_of_forall_not_mem fun j hj =>
      let ⟨x, hx⟩ := hne j (hs hj)
      not_mem_empty x (hv j hj hx)
  · rintro rfl
    simp

theorem packings_erase (S : Finset J) (U : J → Finset ι) (V : Finset ι) (i : ι) :
    packings S U (V.erase i) = (packings S U V).filter (fun M => i ∉ M.biUnion U) := by
  ext M
  rw [mem_filter, mem_packings, mem_packings]
  constructor
  · rintro ⟨hs, hv, hd⟩
    refine ⟨⟨hs, fun j hj => (subset_erase.mp (hv j hj)).1, hd⟩, ?_⟩
    intro h
    obtain ⟨j, hj, hji⟩ := mem_biUnion.mp h
    exact (subset_erase.mp (hv j hj)).2 hji
  · rintro ⟨⟨hs, hv, hd⟩, hi⟩
    exact ⟨hs, fun j hj => subset_erase.mpr
      ⟨hv j hj, fun hji => hi (mem_biUnion.mpr ⟨j, hj, hji⟩)⟩, hd⟩

theorem notMem_packing_sdiff (hj : i ∈ U j) (hM : M ∈ packings S U (V \ U j)) : j ∉ M :=
  fun h => (mem_sdiff.mp ((mem_packings.mp hM).2.1 j h hj)).2 hj

variable [DecidableEq J]

theorem insert_packing (hj : j ∈ through S U V i) (hM : M ∈ packings S U (V \ U j)) :
    insert j M ∈ packings S U V := by
  obtain ⟨hjs, -, hjv⟩ := mem_through.mp hj
  obtain ⟨hs, hv, hd⟩ := mem_packings.mp hM
  refine mem_packings.mpr ⟨insert_subset hjs hs, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hjv
    · exact (subset_sdiff.mp (hv x h)).1
  · rw [coe_insert]
    exact hd.insert fun x hx _ => (subset_sdiff.mp (hv x hx)).2.symm

theorem erase_packing (hM : M ∈ packings S U V) (hj : j ∈ M) :
    M.erase j ∈ packings S U (V \ U j) := by
  obtain ⟨hs, hv, hd⟩ := mem_packings.mp hM
  refine mem_packings.mpr ⟨(erase_subset _ _).trans hs, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, h⟩ := mem_erase.mp hx
    exact subset_sdiff.mpr ⟨hv x h, hd h hj hne⟩
  · exact fun _ hx _ hy hxy =>
      hd (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy

/-- Partition a sum by the unique label (if any) whose support contains the chosen site.
There is no ordering or multiplicity factor. -/
theorem packing_sum {A : Type*} [AddCommMonoid A] (S : Finset J) (U : J → Finset ι)
    (V : Finset ι) (i : ι) (f : Finset J → A) :
    (∑ M ∈ packings S U V, f M) =
      (∑ M ∈ packings S U (V.erase i), f M) +
      ∑ j ∈ through S U V i, ∑ M ∈ packings S U (V \ U j), f (insert j M) := by
  calc
    _ = ∑ M ∈ packings S U V, ((if i ∉ M.biUnion U then f M else 0) +
        ∑ j ∈ through S U V i, if j ∈ M then f M else 0) := by
      refine sum_congr rfl fun M hM => ?_
      obtain ⟨hs, hv, hd⟩ := mem_packings.mp hM
      by_cases hi : i ∈ M.biUnion U
      · obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
        have ht : j ∈ through S U V i := mem_through.mpr ⟨hs hj, hij, hv j hj⟩
        rw [if_neg (not_not.mpr hi), zero_add, sum_eq_single_of_mem j ht, if_pos hj]
        intro l hl hlj
        exact if_neg fun h => hlj (hd.elim h hj fun hdisj =>
          disjoint_left.mp hdisj (mem_through.mp hl).2.1 hij)
      · rw [if_pos hi, sum_eq_zero, add_zero]
        intro j hj
        exact if_neg fun h => hi (mem_biUnion.mpr ⟨j, h, (mem_through.mp hj).2.1⟩)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← packings_erase, sum_comm (s := packings S U V)]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_filter]
      symm
      refine sum_bij' (fun M _ => insert j M) (fun M _ => M.erase j) ?_ ?_ ?_ ?_ ?_
      · exact fun M hM => mem_filter.mpr ⟨insert_packing hj hM, mem_insert_self _ _⟩
      · exact fun M hM => erase_packing (mem_filter.mp hM).1 (mem_filter.mp hM).2
      · exact fun M hM => erase_insert (notMem_packing_sdiff (mem_through.mp hj).2.1 hM)
      · exact fun M hM => insert_erase (mem_filter.mp hM).2
      · exact fun _ _ => rfl

/-- Scalar partition function with activities -a. -/
def Z (S : Finset J) (U : J → Finset ι) (a : J → ℝ) (V : Finset ι) : ℝ :=
  ∑ M ∈ packings S U V, ∏ j ∈ M, -a j

omit [DecidableEq J] in
theorem Z_empty (a : J → ℝ) (hne : ∀ j ∈ S, (U j).Nonempty) : Z S U a ∅ = 1 := by
  simp [Z, packings_empty hne]

theorem Z_recurrence (S : Finset J) (U : J → Finset ι) (a : J → ℝ)
    (V : Finset ι) (i : ι) :
    Z S U a V = Z S U a (V.erase i) -
      ∑ j ∈ through S U V i, a j * Z S U a (V \ U j) := by
  unfold Z
  rw [packing_sum S U V i, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun M hM => ?_
  rw [prod_insert (notMem_packing_sdiff (mem_through.mp hj).2.1 hM), neg_mul]

end Battery.Positive
