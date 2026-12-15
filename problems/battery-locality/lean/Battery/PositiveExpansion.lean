import Battery.PositiveCoefficients
import Battery.PositiveOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Regrouping the operator expansion

The expansion is proved by induction on the available sites, splitting both sides at
a site.  This avoids choosing an ordering of a family or postulating a formal expansion.
Each activity may split into a scalar multiple of minus the identity and an arbitrary
finite sum of operators with the same support.
-/

noncomputable section
open Finset
namespace Battery.Positive

variable {ι I J R : Type*} [DecidableEq ι]
  {S : Finset I} {A : I → Finset ι} {a : I → ℝ}
  {T : Finset J} {U : J → Finset ι} {b : J → ℝ} {π : J → I}
  {V : Finset ι} {i : ι}

private theorem through_sdiff (S : Finset I) (A : I → Finset ι) (V W : Finset ι) (i : ι) :
    through S A (V \ W) i = (through S A V i).filter fun t => Disjoint (A t) W := by
  ext t
  simp only [mem_filter, mem_through, subset_sdiff, and_assoc]

private theorem packing_sdiff (T : Finset J) (U : J → Finset ι) (V : Finset ι)
    {W : Finset ι} (hi : i ∈ W) :
    packings T U (V \ W) =
      (packings T U (V.erase i)).filter fun M => Disjoint W (M.biUnion U) := by
  ext M
  rw [mem_filter, mem_packings, mem_packings, ← biUnion_subset, ← biUnion_subset,
    subset_sdiff, subset_erase, disjoint_comm (a := W)]
  constructor
  · rintro ⟨ht, ⟨hv, hd⟩, hp⟩
    exact ⟨⟨ht, ⟨hv, disjoint_right.mp hd hi⟩, hp⟩, hd⟩
  · rintro ⟨⟨ht, ⟨hv, -⟩, hp⟩, hd⟩
    exact ⟨ht, ⟨hv, hd⟩, hp⟩

/-- Exchange a packing avoiding i with a distinguished compatible support covering i. -/
theorem packing_through_swap {B : Type*} [AddCommMonoid B]
    (S : Finset I) (A : I → Finset ι) (T : Finset J) (U : J → Finset ι)
    (V : Finset ι) (i : ι) (f : Finset J → I → B) :
    (∑ M ∈ packings T U (V.erase i), ∑ t ∈ through S A (V \ M.biUnion U) i, f M t) =
      ∑ t ∈ through S A V i, ∑ M ∈ packings T U (V \ A t), f M t := by
  simp_rw [through_sdiff, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter, ← packing_sdiff T U V (mem_through.mp ht).2.1]

variable [DecidableEq I]

/-- Reassemble one activity from the labels with that parent. -/
def resolved [Ring R] [Algebra ℝ R] (T : Finset J) (π : J → I)
    (a : I → ℝ) (b : J → ℝ) (X : J → R) (t : I) : R :=
  (∑ j ∈ T with π j = t, b j • X j) - a t • (1 : R)

theorem c_recurrence (S : Finset I) (A : I → Finset ι) (a : I → ℝ)
    (V : Finset ι) (U : J → Finset ι) (b : J → ℝ) (i : ι) (M : Finset J) :
    c S A a V U b M = c S A a (V.erase i) U b M -
      ∑ t ∈ through S A (V \ M.biUnion U) i, a t * c S A a (V \ A t) U b M := by
  unfold c
  rw [Z_recurrence S A a (V \ M.biUnion U) i, erase_sdiff_comm, sub_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc, Finset.sdiff_sdiff_left', inter_comm, ← Finset.sdiff_sdiff_left']

omit [DecidableEq I] in
theorem c_insert [DecidableEq J] (S : Finset I) (A : I → Finset ι) (a : I → ℝ)
    (V : Finset ι) (U : J → Finset ι) (b : J → ℝ) {M : Finset J} {j : J} (hj : j ∉ M) :
    c S A a V U b (insert j M) = b j * c S A a (V \ U j) U b M := by
  unfold c
  rw [prod_insert hj, biUnion_insert, sdiff_union_distrib, ← Finset.sdiff_sdiff_left',
    mul_left_comm]

variable [Ring R] [Algebra ℝ R] {X : J → R}

/-- The candidate positive representation, with the scalar activities already summed. -/
def positiveSum (S : Finset I) (A : I → Finset ι) (a : I → ℝ)
    (T : Finset J) (U : J → Finset ι) (b : J → ℝ) (X : J → R) (V : Finset ι) : R :=
  ∑ M ∈ packings T U V, c S A a V U b M • opProd X M

omit [DecidableEq ι] in
theorem LocalCommute.resolved (h : LocalCommute T U X)
    (hs : ∀ j ∈ T, U j = A (π j)) (S : Finset I) (a : I → ℝ) (b : J → ℝ) :
    LocalCommute S A (Positive.resolved T π a b X) := by
  intro t _ u _ hd
  unfold Positive.resolved
  apply Commute.sub_left
  · apply Commute.sub_right
    · refine Commute.sum_left _ _ _ fun j hj => Commute.sum_right _ _ _ fun l hl => ?_
      obtain ⟨hjt, hjπ⟩ := mem_filter.mp hj
      obtain ⟨hlt, hlπ⟩ := mem_filter.mp hl
      have hd' : Disjoint (U j) (U l) := by rw [hs j hjt, hs l hlt, hjπ, hlπ]; exact hd
      exact ((h j hjt l hlt hd').smul_left _).smul_right _
    · exact (Commute.one_right _).smul_right _
  · exact (Commute.one_left _).smul_left _

private theorem avoiding (S : Finset I) (A : I → Finset ι) (a : I → ℝ)
    (T : Finset J) (U : J → Finset ι) (b : J → ℝ) (X : J → R) (V : Finset ι) (i : ι) :
    (∑ M ∈ packings T U (V.erase i), c S A a V U b M • opProd X M) =
      positiveSum S A a T U b X (V.erase i) -
        ∑ t ∈ through S A V i, a t • positiveSum S A a T U b X (V \ A t) := by
  unfold positiveSum
  simp_rw [Finset.smul_sum]
  rw [← packing_through_swap S A T U V i
    (fun M t => a t • c S A a (V \ A t) U b M • opProd X M), ← sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [c_recurrence S A a V U b i M, sub_smul, sum_smul]
  simp_rw [mul_smul]

private theorem group_covering (hπ : ∀ j ∈ T, π j ∈ S) (hs : ∀ j ∈ T, U j = A (π j))
    (b : J → ℝ) (X : J → R) (V : Finset ι) (i : ι) (F : Finset ι → R) :
    (∑ j ∈ through T U V i, (b j • X j) * F (V \ U j)) =
      ∑ t ∈ through S A V i, (∑ j ∈ T with π j = t, b j • X j) * F (V \ A t) := by
  have hmap : ∀ j ∈ through T U V i, π j ∈ through S A V i := by
    intro j hj
    obtain ⟨hjt, hji, hjv⟩ := mem_through.mp hj
    rw [mem_through, ← hs j hjt]
    exact ⟨hπ j hjt, hji, hjv⟩
  rw [← sum_fiberwise_of_maps_to hmap (fun j => (b j • X j) * F (V \ U j))]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_mul]
  obtain ⟨-, hit, htv⟩ := mem_through.mp ht
  refine sum_congr ?_ ?_
  · ext j
    simp only [mem_filter, mem_through]
    refine ⟨fun hj => ⟨hj.1.1, hj.2⟩, ?_⟩
    rintro ⟨hjt, hjπ⟩
    rw [hs j hjt, hjπ]
    exact ⟨⟨hjt, hit, htv⟩, rfl⟩
  · intro j hj
    obtain ⟨hjt, hjπ⟩ := mem_filter.mp hj
    rw [hs j hjt, hjπ]

variable [DecidableEq J]

theorem LocalCommute.positiveSum_recurrence (h : LocalCommute T U X)
    (hπ : ∀ j ∈ T, π j ∈ S) (hs : ∀ j ∈ T, U j = A (π j))
    (a : I → ℝ) (b : J → ℝ) (V : Finset ι) (i : ι) :
    positiveSum S A a T U b X V = positiveSum S A a T U b X (V.erase i) +
      ∑ t ∈ through S A V i, Positive.resolved T π a b X t *
        positiveSum S A a T U b X (V \ A t) := by
  let F := positiveSum S A a T U b X
  have cover : (∑ j ∈ through T U V i, ∑ M ∈ packings T U (V \ U j),
      c S A a V U b (insert j M) • opProd X (insert j M)) =
      ∑ j ∈ through T U V i, (b j • X j) * F (V \ U j) := by
    refine sum_congr rfl fun j hj => ?_
    unfold F positiveSum
    rw [mul_sum]
    refine sum_congr rfl fun M hM => ?_
    have hn := notMem_packing_sdiff (mem_through.mp hj).2.1 hM
    rw [c_insert S A a V U b hn, opProd_insert hn (h.on_packing (insert_packing hj hM)),
      smul_mul_assoc, mul_smul_comm, mul_smul]
  conv_lhs => unfold positiveSum
  rw [packing_sum T U V i, avoiding, cover, group_covering hπ hs b X V i F]
  unfold F Positive.resolved
  simp_rw [sub_mul, smul_mul_assoc, one_mul, sum_sub_distrib]
  abel

/-- Actual operator expansion over pairwise-disjoint finite label sets. -/
theorem opSum_eq_positiveSum (hc : LocalCommute T U X)
    (hπ : ∀ j ∈ T, π j ∈ S) (hs : ∀ j ∈ T, U j = A (π j))
    (hne : ∀ t ∈ S, (A t).Nonempty)
    {Y : I → R} (hY : ∀ t ∈ S, Y t = resolved T π a b X t) (V : Finset ι) :
    opSum S A Y V = positiveSum S A a T U b X V := by
  have hcY : LocalCommute S A Y := by
    intro t ht u hu hd
    rw [hY t ht, hY u hu]
    exact hc.resolved hs S a b t ht u hu hd
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have hut : ∀ j ∈ T, (U j).Nonempty := by
        intro j hj
        rw [hs j hj]
        exact hne _ (hπ j hj)
      simp [opSum_empty Y hne, positiveSum, packings_empty hut, c, Z_empty a hne]
    · rw [hcY.opSum_recurrence V i, hc.positiveSum_recurrence hπ hs a b V i,
        ih _ (erase_ssubset hi)]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hts, _, htv⟩ := mem_through.mp ht
      rw [hY t hts, ih _ (sdiff_ssubset htv (hne t hts))]

end Battery.Positive
