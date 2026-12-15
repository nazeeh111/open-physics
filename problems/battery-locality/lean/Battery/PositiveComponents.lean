import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Lemmas
import Battery.PositiveTree
import Mathlib.Data.Finset.Union

/-!
# Components of sets of distinct interaction labels

Working with distinct labels avoids counting shuffles of repeated labels.  The
cut definition on positions agrees with the one on the image of a nonempty-support
word.  A distinguished site determines a unique connected component when covered.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J L : Type*} [DecidableEq J]

/-- Connectivity of the overlap graph on a specified set of labels. -/
def Joined (U : J → Finset ι) (D : Finset J) : Prop :=
  ∀ C ⊂ D, C.Nonempty → ∃ x ∈ C, ∃ y ∈ D \ C, ¬Disjoint (U x) (U y)

/-- The set of distinct labels that occur, regardless of multiplicity. -/
def labels [Fintype L] (w : L → J) : Finset J := univ.image w

variable {U : J → Finset ι} {C D E : Finset J} {i : ι}

theorem connected_iff_joined [Fintype L] (hne : ∀ j, (U j).Nonempty) (w : L → J) :
    Connected U w ↔ Joined U (labels w) := by
  constructor
  · intro hc M hm hneM
    obtain ⟨j, hj⟩ := hneM
    obtain ⟨x, _, hx⟩ := mem_image.mp (hm.1 hj)
    obtain ⟨l, hl, hlm⟩ := (ssubset_iff_of_subset hm.1).mp hm
    obtain ⟨y, _, hy⟩ := mem_image.mp hl
    let P := univ.filter fun t => w t ∈ M
    have hxP : x ∈ P := mem_filter.mpr ⟨mem_univ _, by rw [hx]; exact hj⟩
    have hyP : y ∉ P := fun hy' => hlm (hy ▸ (mem_filter.mp hy').2)
    obtain ⟨x', hx', y', hy', hd⟩ := hc P ⟨x, hxP⟩ (by
      intro he
      exact hyP (he.symm ▸ mem_univ y))
    exact ⟨w x', (mem_filter.mp hx').2, w y', mem_sdiff.mpr
      ⟨mem_image_of_mem _ (mem_univ y'), fun h => hy' (mem_filter.mpr ⟨mem_univ _, h⟩)⟩, hd⟩
  · intro hc M hneM hM
    have hm : M.image w ⊆ labels w := image_subset_image (subset_univ M)
    by_cases he : labels w ⊆ M.image w
    · have hy : ∃ y, y ∉ M := by
        exact not_forall.mp fun h => hM (eq_univ_of_forall h)
      obtain ⟨y, hy⟩ := hy
      obtain ⟨x, hx, heq⟩ := mem_image.mp (he (mem_image_of_mem _ (mem_univ y)))
      obtain ⟨t, ht⟩ := hne (w y)
      refine ⟨x, hx, y, hy, ?_⟩
      rw [heq]
      exact not_disjoint_iff.mpr ⟨t, ht, ht⟩
    · obtain ⟨x, hx, y, hy, hd⟩ := hc _ ⟨hm, he⟩ (hneM.image w)
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨hyl, hyn⟩ := mem_sdiff.mp hy
      obtain ⟨y', -, rfl⟩ := mem_image.mp hyl
      exact ⟨x', hx', y', fun h => hyn (mem_image_of_mem _ h), hd⟩

private theorem Joined.insert {j x : J} (hc : Joined U C) (hx : x ∈ C)
    (hd : ¬Disjoint (U x) (U j)) : Joined U (insert j C) := by
  intro M hm hne
  by_cases hmc : (M ∩ C).Nonempty
  · by_cases hcm : C ⊆ M
    · have hjm : j ∉ M := fun h => hm.2 (insert_subset h hcm)
      exact ⟨x, hcm hx, j, mem_sdiff.mpr ⟨mem_insert_self _ _, hjm⟩, hd⟩
    · have hs : M ∩ C ⊂ C := ⟨inter_subset_right, fun h => hcm (h.trans inter_subset_left)⟩
      obtain ⟨u, hu, v, hv, hdisj⟩ := hc _ hs hmc
      obtain ⟨hvc, hvn⟩ := mem_sdiff.mp hv
      exact ⟨u, (mem_inter.mp hu).1, v, mem_sdiff.mpr
        ⟨mem_insert_of_mem hvc, fun h => hvn (mem_inter.mpr ⟨h, hvc⟩)⟩, hdisj⟩
  · obtain ⟨u, hu⟩ := hne
    have huj : u = j := (mem_insert.mp (hm.1 hu)).resolve_right
      (fun h => hmc ⟨u, mem_inter.mpr ⟨hu, h⟩⟩)
    subst u
    exact ⟨j, hu, x, mem_sdiff.mpr
      ⟨mem_insert_of_mem hx, fun h => hmc ⟨x, mem_inter.mpr ⟨h, hx⟩⟩⟩,
      fun h => hd h.symm⟩

variable [DecidableEq ι]

/-- A component is connected and has no overlap with the rest. -/
def Component (U : J → Finset ι) (D C : Finset J) : Prop :=
  C ⊆ D ∧ Joined U C ∧ Disjoint (C.biUnion U) ((D \ C).biUnion U)

theorem component_exists (hi : i ∈ D.biUnion U) :
    ∃ C, Component U D C ∧ i ∈ C.biUnion U := by
  let states := D.powerset.filter fun C => Joined U C ∧ i ∈ C.biUnion U
  have hstates : states.Nonempty := by
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    refine ⟨{j}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hj), ?_,
      mem_biUnion.mpr ⟨j, mem_singleton_self _, hij⟩⟩⟩
    intro E hE hne
    obtain ⟨x, hx⟩ := hne
    have hxj := mem_singleton.mp (hE.1 hx)
    exact (hE.2 (singleton_subset_iff.mpr (hxj ▸ hx))).elim
  obtain ⟨C, hC, hmax⟩ := states.exists_max_image Finset.card hstates
  obtain ⟨hs, hc, hic⟩ := mem_filter.mp hC
  have hcd := mem_powerset.mp hs
  refine ⟨C, ⟨hcd, hc, ?_⟩, hic⟩
  by_contra hd
  obtain ⟨t, htc, htrest⟩ := not_disjoint_iff.mp hd
  obtain ⟨x, hx, htx⟩ := mem_biUnion.mp htc
  obtain ⟨y, hy, hty⟩ := mem_biUnion.mp htrest
  obtain ⟨hyd, hyn⟩ := mem_sdiff.mp hy
  have hnew : insert y C ∈ states := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hyd hcd),
      hc.insert hx (not_disjoint_iff.mpr ⟨t, htx, hty⟩), ?_⟩
    rw [biUnion_insert]
    exact mem_union_right _ hic
  exact (not_le.mpr (card_lt_card (ssubset_insert hyn))) (hmax _ hnew)

/-- Every connected family touching a component is contained in it. -/
theorem Component.contains (hc : Component U D C) (he : Joined U E) (hed : E ⊆ D)
    (hic : i ∈ C.biUnion U) (hie : i ∈ E.biUnion U) : E ⊆ C := by
  have hx : (E ∩ C).Nonempty := by
    obtain ⟨x, hx, hix⟩ := mem_biUnion.mp hie
    refine ⟨x, mem_inter.mpr ⟨hx, ?_⟩⟩
    by_contra hxc
    exact disjoint_left.mp hc.2.2 hic
      (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hed hx, hxc⟩, hix⟩)
  by_contra hne
  have hs : E ∩ C ⊂ E := ⟨inter_subset_left, fun h => hne (h.trans inter_subset_right)⟩
  obtain ⟨x, hx, y, hy, hd⟩ := he _ hs hx
  obtain ⟨hye, hyn⟩ := mem_sdiff.mp hy
  have hyc : y ∉ C := fun h => hyn (mem_inter.mpr ⟨hye, h⟩)
  obtain ⟨t, htx, hty⟩ := not_disjoint_iff.mp hd
  exact disjoint_left.mp hc.2.2 (mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, htx⟩)
    (mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨hed hye, hyc⟩, hty⟩)

theorem Component.unique (hc : Component U D C) (he : Component U D E)
    (hic : i ∈ C.biUnion U) (hie : i ∈ E.biUnion U) : C = E :=
  Subset.antisymm (he.contains hc.2.1 hc.1 hie hic) (hc.contains he.2.1 he.1 hic hie)

end Battery.Positive

end

/-!
# From exact-label coefficients to the packing sum

The sum over subsets of the labels in S recovers the full operator on S.  If those
operators multiply across disjoint supports then the exact-label coefficients do too.
Component extraction therefore uses only finite sets, with no choice of ordering of
identical letters.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J R : Type*} [DecidableEq J] [Ring R]

/-- The subset sum transform on a finite label family. -/
def subsetSum (B : Finset J → R) (S : Finset J) := ∑ D ∈ S.powerset, B D

theorem eq_of_subsetSum {B B' : Finset J → R} {S : Finset J}
    (h : ∀ T ⊆ S, subsetSum B T = subsetSum B' T) : B S = B' S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he := h S (Subset.refl S)
    have hS : S ∈ S.powerset := mem_powerset.mpr (Subset.refl S)
    have hp : ∑ D ∈ S.powerset.erase S, B D = ∑ D ∈ S.powerset.erase S, B' D := by
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp hD
      have hd := mem_powerset.mp hm
      exact ih D ⟨hd, fun h' => hne (Subset.antisymm hd h')⟩ fun T ht => h T (ht.trans hd)
    unfold subsetSum at he
    rw [← add_sum_erase _ B hS, ← add_sum_erase _ B' hS, hp] at he
    exact add_right_cancel he

private theorem split_union {S T C D : Finset J} (hd : Disjoint S T) (hc : C ⊆ S)
    (he : D ⊆ T) : (C ∪ D) ∩ S = C := by
  rw [union_inter_distrib_right, inter_eq_left.mpr hc,
    Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left he), union_empty]

theorem subsetSum_union {S T : Finset J} (hd : Disjoint S T) (B : Finset J → R) :
    (∑ C ∈ S.powerset, ∑ D ∈ T.powerset, B (C ∪ D)) = subsetSum B (S ∪ T) := by
  rw [← sum_product']
  refine sum_bij' (fun z _ => z.1 ∪ z.2) (fun D _ => (D ∩ S, D ∩ T)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h1) (mem_powerset.mp h2))
  · exact fun D _ => mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨C, D⟩ hz
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    have hc : C ⊆ S := mem_powerset.mp h1
    have he : D ⊆ T := mem_powerset.mp h2
    exact Prod.ext (split_union hd hc he) (by
      change (C ∪ D) ∩ T = D
      rw [union_comm]
      exact split_union hd.symm he hc)
  · intro D hD
    exact (inter_union_distrib_left D S T).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
  · exact fun _ _ => rfl

/-- Invert the subset sum in both variables to recover multiplication of exact terms. -/
theorem mul_of_subsetSum {S T : Finset J} (hd : Disjoint S T) {B : Finset J → R}
    (h : ∀ C ⊆ S, ∀ D ⊆ T, subsetSum B (C ∪ D) = subsetSum B C * subsetSum B D) :
    B (S ∪ T) = B S * B T := by
  apply eq_of_subsetSum (B := fun D => B (S ∪ D)) (B' := fun D => B S * B D)
  intro D hD
  apply eq_of_subsetSum (B := fun C => ∑ E ∈ D.powerset, B (C ∪ E))
    (B' := fun C => ∑ E ∈ D.powerset, B C * B E)
  intro C hC
  unfold subsetSum
  rw [subsetSum_union (hd.mono hC hD), h C hC D hD]
  unfold subsetSum
  rw [sum_mul_sum]

variable [Fintype J] [DecidableEq ι] {U : J → Finset ι} {B : Finset J → R}
  {C D E : Finset J} {V : Finset ι} {i : ι}

/-- Available labels in a volume. -/
def allowed (U : J → Finset ι) (V : Finset ι) : Finset J :=
  univ.filter fun j => U j ⊆ V

omit [DecidableEq J] in
theorem subset_allowed :
    D ⊆ allowed U V ↔ D.biUnion U ⊆ V := by
  rw [biUnion_subset]
  constructor
  · exact fun h j hj => (mem_filter.mp (h hj)).2
  · exact fun h j hj => mem_filter.mpr ⟨mem_univ _, h j hj⟩

omit [Fintype J] [DecidableEq J] in
theorem label_disjoint (hne : ∀ j, (U j).Nonempty)
    (hd : Disjoint (C.biUnion U) (D.biUnion U)) : Disjoint C D := by
  refine disjoint_left.mpr fun j hj h' => ?_
  obtain ⟨x, hx⟩ := hne j
  exact disjoint_left.mp hd (mem_biUnion.mpr ⟨j, hj, hx⟩) (mem_biUnion.mpr ⟨j, h', hx⟩)

private theorem component_filter (hne : ∀ j, (U j).Nonempty) (hc : Joined U C)
    (hcv : C ⊆ allowed U V) (f : Finset J → R) :
    (∑ D ∈ (allowed U V).powerset with Component U D C, f D) =
      ∑ E ∈ (allowed U (V \ C.biUnion U)).powerset, f (C ∪ E) := by
  symm
  refine sum_bij' (fun E _ => C ∪ E) (fun D _ => D \ C) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hv, hd⟩ := subset_sdiff.mp (subset_allowed.mp (mem_powerset.mp hE))
    have hdc := label_disjoint hne hd.symm
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hcv (subset_allowed.mpr hv)),
      subset_union_left, hc, ?_⟩
    rw [union_sdiff_cancel_left hdc]
    exact hd.symm
  · intro D hD
    obtain ⟨hD, -, -, hd⟩ := mem_filter.mp hD
    exact mem_powerset.mpr (subset_allowed.mpr (subset_sdiff.mpr
      ⟨subset_allowed.mp (sdiff_subset.trans (mem_powerset.mp hD)), hd.symm⟩))
  · intro E hE
    have hd := (subset_sdiff.mp (subset_allowed.mp (mem_powerset.mp hE))).2
    exact union_sdiff_cancel_left (label_disjoint hne hd.symm)
  · exact fun D hD => union_sdiff_of_subset (mem_filter.mp hD).2.1
  · exact fun _ _ => rfl

/-- Split a subset sum into families avoiding i and families with the indicated
unique connected component. -/
theorem component_sum (hne : ∀ j, (U j).Nonempty) (V : Finset ι) (i : ι)
    (f : Finset J → R) :
    subsetSum f (allowed U V) = subsetSum f (allowed U (V.erase i)) +
      ∑ C ∈ (allowed U V).powerset with Joined U C ∧ i ∈ C.biUnion U,
        ∑ E ∈ (allowed U (V \ C.biUnion U)).powerset, f (C ∪ E) := by
  have hav : (allowed U (V.erase i)).powerset =
      (allowed U V).powerset.filter (fun D => i ∉ D.biUnion U) := by
    ext D
    simp only [mem_filter, mem_powerset, subset_allowed, subset_erase]
  let P := (allowed U V).powerset.filter fun C => Joined U C ∧ i ∈ C.biUnion U
  calc
    _ = ∑ D ∈ (allowed U V).powerset, ((if i ∉ D.biUnion U then f D else 0) +
        ∑ C ∈ P, if Component U D C then f D else 0) := by
      refine sum_congr rfl fun D hD => ?_
      by_cases hi : i ∈ D.biUnion U
      · obtain ⟨C, hc, hic⟩ := component_exists hi
        have hp : C ∈ P := mem_filter.mpr
          ⟨mem_powerset.mpr (hc.1.trans (mem_powerset.mp hD)), hc.2.1, hic⟩
        rw [if_neg (not_not.mpr hi), zero_add, sum_eq_single_of_mem C hp, if_pos hc]
        intro E he hne'
        exact if_neg fun he' => hne' (he'.unique hc (mem_filter.mp he).2.2 hic)
      · rw [if_pos hi, sum_eq_zero, add_zero]
        intro C hc
        exact if_neg fun h => hi
          (biUnion_subset_biUnion_of_subset_left U h.1 (mem_filter.mp hc).2.2)
    _ = _ := by
      unfold subsetSum
      rw [sum_add_distrib, ← sum_filter, ← hav, sum_comm (s := (allowed U V).powerset)]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      obtain ⟨hsc, hc, -⟩ := mem_filter.mp hC
      rw [← sum_filter, component_filter hne hc (mem_powerset.mp hsc)]

/-- Sum the connected exact-label coefficients with prescribed support. -/
def grouped (U : J → Finset ι) (B : Finset J → R) (W : Finset ι) : R :=
  ∑ C ∈ (univ : Finset J).powerset with Joined U C ∧ C.biUnion U = W, B C

/-- All nonempty subsets of a finite ambient volume. -/
def supports (Ω : Finset ι) := Ω.powerset.filter Finset.Nonempty

omit [DecidableEq ι] in
theorem mem_supports {Ω W : Finset ι} : W ∈ supports Ω ↔ W ⊆ Ω ∧ W.Nonempty := by
  simp only [supports, mem_filter, mem_powerset]

end Battery.Positive
