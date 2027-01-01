import QuotaExchange

/-!
# Attainment by a prefix and an explicit row

Assume the labels are already listed in increasing cross-product order.
For a fixed cap d, the prefix of size 2d+1 gives the largest possible
low-class minimum among groups of that size. All comparisons use products
and allow repeated or vanishing entries.
-/

noncomputable section
open Finset
namespace Quota
namespace Probes

variable {α : Type*} [Fintype α] [DecidableEq α] {H : ℝ}
variable (P : Probes α H)

/-- Replacing selected entries by no more costly ones cannot increase
the price. Only the two set differences need to be ordered. -/
theorem ordered_price {A B : Finset α} (size : A.card = B.card)
    (order : ∀ i ∈ A \ B, ∀ j ∈ B \ A, P.l i * P.r j ≤ P.l j * P.r i) :
    P.U A ≤ P.U B := by
  generalize count : (A \ B).card = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases sub : A ⊆ B
    · rw [eq_of_subset_of_card_le sub size.ge]
    have other : ¬B ⊆ A := by
      intro h
      exact sub (by rw [eq_of_subset_of_card_le h size.le])
    obtain ⟨i,ia,ib⟩ := not_subset.mp sub
    obtain ⟨j,jb,ja⟩ := not_subset.mp other
    have ji : j ≠ i := fun e => ja (e.symm ▸ ia)
    let D := insert i (B.erase j)
    have absent : i ∉ B.erase j := fun h => ib (erase_subset _ _ h)
    have card : A.card = D.card := by
      unfold D
      rw [card_insert_of_not_mem absent, card_erase_of_mem jb, size]
      have := card_pos.mpr ⟨j,jb⟩
      omega
    have step : P.U D ≤ P.U B := by
      apply le_of_not_gt
      intro inc
      have q : P.U (insert j (B.erase j)) < P.U (insert i (B.erase j)) := by
        rw [insert_erase jb]
        exact inc
      exact not_lt_of_ge (order i (mem_sdiff.mpr ⟨ia,ib⟩) j (mem_sdiff.mpr ⟨jb,ja⟩))
        (P.exchange ji (not_mem_erase _ _) absent q)
    have left : A \ D ⊆ A \ B := by
      intro x hx
      obtain ⟨xa,xd⟩ := mem_sdiff.mp hx
      have ne : x ≠ j := fun e => ja (e ▸ xa)
      exact mem_sdiff.mpr ⟨xa,fun xb => xd (mem_insert_of_mem (mem_erase.mpr ⟨ne,xb⟩))⟩
    have right : D \ A ⊆ B \ A := by
      intro x hx
      obtain ⟨xd,xa⟩ := mem_sdiff.mp hx
      have ne : x ≠ i := fun e => xa (e.symm ▸ ia)
      exact mem_sdiff.mpr ⟨erase_subset _ _ ((mem_insert.mp xd).resolve_left ne), xa⟩
    have strict : A \ D ⊂ A \ B := by
      refine ssubset_def.mpr ⟨left, ?_⟩
      intro back
      exact (mem_sdiff.mp (back (mem_sdiff.mpr ⟨ia,ib⟩))).2 (mem_insert_self _ _)
    have small : (A \ D).card < k := (card_lt_card strict).trans_eq count
    exact (ih _ small card (fun x hx y hy => order x (left hx) y (right hy)) rfl).trans step

variable {m d : ℕ} {T G : Finset α}

/-- T takes the d cheapest labels overall, all inside G, and the
m-d cheapest outsiders. It minimizes the forward price on the low class. -/
theorem low_by_blocks (row : T.card = m) (tight : hits G T = d)
    (inside : ∀ i ∈ T ∩ G, ∀ j ∉ T ∩ G, P.l i * P.r j ≤ P.l j * P.r i)
    (outside : ∀ i ∈ T \ G, ∀ j ∉ T, j ∉ G → P.l i * P.r j ≤ P.l j * P.r i) :
    P.Low m G d (P.U T) := by
  intro S cs quota
  unfold hits at tight quota
  have enough : m-d ≤ (S \ G).card := by
    have := card_sdiff_add_card_inter S G
    omega
  obtain ⟨K,sub,ck⟩ := choose_count enough
  let B := (T ∩ G) ∪ K
  have dis : Disjoint (T ∩ G) K := disjoint_left.mpr fun _ hi hk =>
    (mem_sdiff.mp (sub hk)).2 (mem_inter.mp hi).2
  have cb : B.card = m := by
    have h := card_le_card (inter_subset_left (s₁ := T) (s₂ := G))
    unfold B
    rw [card_union_of_disjoint dis,tight,ck]
    omega
  have first : P.U T ≤ P.U B := by
    refine P.ordered_price (row.trans cb.symm) ?_
    intro i hi j hj
    obtain ⟨it,ib⟩ := mem_sdiff.mp hi
    obtain ⟨jb,jt⟩ := mem_sdiff.mp hj
    have jk := (mem_union.mp jb).resolve_left (fun h => jt (mem_inter.mp h).1)
    exact outside i (mem_sdiff.mpr ⟨it,fun ig => ib (mem_union.mpr
      (Or.inl (mem_inter.mpr ⟨it,ig⟩)))⟩) j jt (mem_sdiff.mp (sub jk)).2
  refine first.trans (P.ordered_price (cb.trans cs.symm) ?_)
  intro i hi j hj
  obtain ⟨ib,isout⟩ := mem_sdiff.mp hi
  have ig := (mem_union.mp ib).resolve_right (fun h => isout (mem_sdiff.mp (sub h)).1)
  exact inside i ig j (fun h => (mem_sdiff.mp hj).2 (mem_union.mpr (Or.inl h)))

/-- An arbitrary competing group of the same size has a low row
costing at most U(T). Enlarge the fixed inside block by enough
outsiders of the competing group, then fill inside T union G. -/
theorem rival_row (row : T.card = m) (tight : hits G T = d)
    (order : ∀ i ∈ G, ∀ j ∉ G, P.l i * P.r j ≤ P.l j * P.r i)
    (K : Finset α) (same : K.card = G.card) :
    ∃ S : Finset α, S.card = m ∧ hits K S ≤ d ∧ P.U S ≤ P.U T := by
  unfold hits at tight
  have cover := card_union_add_card_inter T G
  have enough : m-d ≤ ((T ∪ G) \ K).card := by
    have := card_sdiff_add_card_inter (T ∪ G) K
    have cut := card_le_card (inter_subset_right (s₁ := T ∪ G) (s₂ := K))
    omega
  obtain ⟨X,xin,cx⟩ := choose_count enough
  have fit : (T ∩ G) ∪ X ⊆ T ∪ G :=
    union_subset (inter_subset_left.trans subset_union_left) (xin.trans sdiff_subset)
  have cnt := card_le_card (inter_subset_left (s₁ := T) (s₂ := G))
  have base : ((T ∩ G) ∪ X).card ≤ m := by
    have := card_union_le (T ∩ G) X
    omega
  obtain ⟨S,lo,hi,cs⟩ := exists_subsuperset_card_eq fit base
    (by rw [← row]; exact card_le_card subset_union_left)
  have xsub : X ⊆ S \ K := by
    intro i hx
    exact mem_sdiff.mpr ⟨lo (mem_union.mpr (Or.inr hx)),(mem_sdiff.mp (xin hx)).2⟩
  refine ⟨S,cs,?_,P.ordered_price (cs.trans row.symm) ?_⟩
  · unfold hits
    have := card_sdiff_add_card_inter S K
    have bound := card_le_card xsub
    omega
  · intro i ih j jh
    obtain ⟨isub,it⟩ := mem_sdiff.mp ih
    obtain ⟨jt,js⟩ := mem_sdiff.mp jh
    exact order i ((mem_union.mp (hi isub)).resolve_left it) j
      (fun jg => js (lo (mem_union.mpr (Or.inl (mem_inter.mpr ⟨jt,jg⟩)))))

end Probes

/-- Positions 0 through k-1 in a list of n labels. -/
def first (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

theorem mem_first {n k : ℕ} {i : Fin n} : i ∈ first n k ↔ i.val < k := by
  simp [first]

theorem card_first {n k : ℕ} (h : k ≤ n) : (first n k).card = k := by
  have img : first n k = univ.image (fun i : Fin k => i.castLE h) := by
    ext j
    rw [mem_first, mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj⟩,mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact i.isLt
  have inj : Function.Injective (fun i : Fin k => i.castLE h) := by
    intro i j e
    exact Fin.ext (congrArg (fun v : Fin n => v.val) e)
  rw [img,card_image_of_injective _ inj,card_fin]

/-- Zero-based version of the row R_{d+1} in the sorted list. -/
def prefixRow (n m d : ℕ) : Finset (Fin n) :=
  first n d ∪ (first n (m+d+1) \ first n (2*d+1))

theorem prefix_counts {n m d : ℕ} (size : 2*m ≤ n) (cap : d < m) :
    (prefixRow n m d).card = m ∧ hits (first n (2*d+1)) (prefixRow n m d) = d := by
  have cut : prefixRow n m d ∩ first n (2*d+1) = first n d := by
    ext i
    simp only [prefixRow,mem_inter,mem_union,mem_sdiff,mem_first]
    omega
  have cover : prefixRow n m d ∪ first n (2*d+1) = first n (m+d+1) := by
    ext i
    simp only [prefixRow,mem_union,mem_sdiff,mem_first]
    omega
  have c := card_union_add_card_inter (prefixRow n m d) (first n (2*d+1))
  rw [cover,cut,card_first (by omega),card_first (by omega),card_first (by omega)] at c
  unfold hits
  rw [cut,card_first (by omega)]
  omega

namespace Probes

variable {n m d : ℕ} {H p : ℝ} (P : Probes (Fin n) H)

/-- The explicit row attains the low minimum of the prefix. Its price
also bounds the low minimum of every competing group of size 2d+1. -/
theorem prefix_optimum (size : 2*m ≤ n) (cap : d < m)
    (sorted : ∀ i j, i.val ≤ j.val → P.l i * P.r j ≤ P.l j * P.r i) :
    P.Low m (first n (2*d+1)) d (P.U (prefixRow n m d)) ∧
    ∀ K : Finset (Fin n), K.card = 2*d+1 →
      ∃ S : Finset (Fin n), S.card = m ∧ hits K S ≤ d ∧ P.U S ≤ P.U (prefixRow n m d) := by
  obtain ⟨row,tight⟩ := prefix_counts size cap
  constructor
  · refine P.low_by_blocks row tight ?_ ?_
    · intro i hi j hj
      apply sorted
      simp only [prefixRow,mem_inter,mem_union,mem_sdiff,mem_first] at hi hj
      omega
    · intro i hi j hj hg
      apply sorted
      simp only [prefixRow,mem_union,mem_sdiff,mem_first] at hi hj hg
      omega
  · intro K ck
    refine P.rival_row row tight ?_ K (ck.trans (card_first (by omega)).symm)
    intro i hi j hj
    exact sorted i j (by rw [mem_first] at hi hj; omega)

/-- For a strict target the one sorted row is a complete test at a fixed
cap and forward pair. A separate pair may initially be used on the high class. -/
theorem prefix_certificate (size : 2*m ≤ n) (cap : d < m)
    (sorted : ∀ i j, i.val ≤ j.val → P.l i * P.r j ≤ P.l j * P.r i)
    (gap : H < p) :
    (∃ (K : Finset (Fin n)) (Q : Probes (Fin n) H),
      K.card = 2*d+1 ∧ P.Both Q m K d p) ↔ p ≤ P.U (prefixRow n m d) := by
  obtain ⟨low,best⟩ := P.prefix_optimum size cap sorted
  constructor
  · rintro ⟨K,_,ck,cert⟩
    obtain ⟨S,cs,quota,price⟩ := best K ck
    exact (cert.1 S cs quota).trans price
  · intro bound
    have cnt : (first n (2*d+1)).card = 2*d+1 := card_first (by omega)
    refine ⟨_,P.swap,cnt,P.shared_pair (by simpa using size) cnt.le gap ?_⟩
    exact fun S cs quota => bound.trans (low S cs quota)

end Probes
end Quota
