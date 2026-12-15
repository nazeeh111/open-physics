import Battery.CycleTensor
import Battery.Problem

/-! # Tensor supports of the complete-graph construction -/

noncomputable section
open Finset Matrix
open scoped Kronecker Matrix.L2OpNorm
namespace Battery.Cycle

open Witness (Edge Aux signed signed_apply edgeZ zEdges toggle zBit)
open Qubit (Bits Native cut agreeOff BatteryOn ChargerOn)

section Local

variable {α δ : Type} [DecidableEq α] [Fintype α]

def On (S : Finset α) (A : Native α) : Prop :=
  ∃ m : Matrix (↥S → Bool) (↥S → Bool) ℂ, ∀ x y,
    A x y = if agreeOff S x y then m (cut S x) (cut S y) else 0

def fill (S : Finset α) (b : S → Bool) : Bits α :=
  fun i => if h : i ∈ S then b ⟨i, h⟩ else false

omit [Fintype α] in
theorem cut_fill (S : Finset α) (b : S → Bool) : cut S (fill S b) = b := by
  funext j
  simp [cut, fill, j.property]

theorem on_signed (S : Finset α) (f : Bits α → Bits α) (w : Bits α → ℂ)
    (ho : ∀ x j, j ∉ S → f x j = x j)
    (hf : ∀ x y, cut S x = cut S y → cut S (f x) = cut S (f y))
    (hw : ∀ x y, cut S x = cut S y → w x = w y) : On S (signed f w) := by
  refine ⟨signed (fun b => cut S (f (fill S b))) (fun b => w (fill S b)), ?_⟩
  intro x y
  rw [signed_apply, signed_apply, hf _ _ (cut_fill S (cut S x)), hw _ _ (cut_fill S (cut S x))]
  by_cases h : agreeOff S x y
  · have he : cut S y = cut S (f x) ↔ y = f x := by
      constructor
      · intro he
        funext j
        by_cases hj : j ∈ S
        · exact congrFun he ⟨j,hj⟩
        · exact (h j hj).symm.trans (ho x j hj).symm
      · rintro rfl
        rfl
    simp only [if_pos h, he]
  · have hn : y ≠ f x := by
      rintro rfl
      exact h fun j hj => (ho x j hj).symm
    rw [if_neg h, if_neg hn]

theorem On.battery [DecidableEq δ] {S : Finset α} {A : Native α} (h : On S A) :
    BatteryOn S (A ⊗ₖ (1 : Matrix δ δ ℂ)) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩
  rw [kronecker_apply, Matrix.one_apply, hm]
  by_cases he : agreeOff S x y <;> by_cases hh : a = b <;> simp [he, hh]

theorem On.charger {S : Finset α} {A : Native α} (h : On S A) (R : Matrix δ δ ℂ) :
    ChargerOn S (A ⊗ₖ R) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m ⊗ₖ R, ?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩
  rw [kronecker_apply, hm, kronecker_apply]
  by_cases he : agreeOff S x y <;> simp [he]

end Local

variable {ι : Type} [LinearOrder ι] [Fintype ι]

def starSet (i : ι) : Finset (Edge ι) := univ.filter fun p => p.val.1 = i ∨ p.val.2 = i

theorem mem_star (i : ι) (p : Edge ι) :
    p ∈ starSet i ↔ p.val.1 = i ∨ p.val.2 = i := by simp [starSet]

theorem star_size (i : ι) : (starSet i).card = Fintype.card ι - 1 := by
  let includeEdge : Edge ι → Witness.Site ι := Sum.inr
  have hin : Function.Injective includeEdge := fun _ _ h => Sum.inr.inj h
  have he : (starSet i).image includeEdge = (Witness.bSupport i).erase (Sum.inl i) := by
    ext s
    cases s with
    | inl j => simp [includeEdge, Witness.private_mem, eq_comm]
    | inr p => simp [includeEdge, Witness.edge_mem, mem_star, eq_comm]
  have hi : Sum.inl i ∈ Witness.bSupport i := (Witness.private_mem i i).mpr rfl
  rw [← card_image_of_injective (starSet i) hin, he, card_erase_of_mem hi, Witness.bSupport_card]

theorem P_on (i : ι) : On (starSet i) (P i) := by
  refine on_signed _ (toggle i) (zEdges i) ?_ ?_ ?_
  · intro x p h
    exact if_neg (fun hp => h ((mem_star i p).mpr (Or.inl hp)))
  · intro x y he
    funext p
    have hp : x p.val = y p.val := congrFun he p
    simp only [cut, toggle, hp]
  · intro x y he
    unfold zEdges
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j < i
    · have hm : (⟨(j,i),h⟩ : Edge ι) ∈ starSet i := (mem_star i _).mpr (Or.inr rfl)
      have hp : x ⟨(j,i),h⟩ = y ⟨(j,i),h⟩ := congrFun he ⟨_,hm⟩
      simp [edgeZ, h, hp]
    · simp [edgeZ, h]

theorem X_on (p : Edge ι) : On {p} (X p) := by
  refine on_signed _ (change p) (fun _ => 1) ?_ ?_ (fun _ _ _ => rfl)
  · intro x q h
    exact if_neg (fun he => h (mem_singleton.mpr he))
  · intro x y he
    funext q
    have hq : x q.val = y q.val := congrFun he q
    simp only [cut, change, hq]

theorem Z_on (p : Edge ι) : On {p} (Z p) := by
  refine on_signed _ id (fun x => zBit (x p)) (fun _ _ _ => rfl)
    (fun _ _ h => h) ?_
  intro x y he
  exact congrArg zBit (congrFun he ⟨p, mem_singleton_self _⟩)

theorem B_on (i : ι) : BatteryOn (starSet i) (B i) := (P_on i).battery

variable (u : Assignment ι)

theorem C_on (i : ι) : ChargerOn {u.edge i} (C u i) := by
  have hd : On {u.edge i} (D u i) := by
    unfold D
    split
    · exact Z_on _
    · exact X_on _
  exact hd.charger _

theorem active_eq (i : ι) : Qubit.active (C u i) = {u.edge i} := by
  have hs := Qubit.active_le (C_on u i)
  refine Subset.antisymm hs (singleton_subset_iff.mpr ?_)
  by_contra h
  have ha : Qubit.active (C u i) = ∅ := by
    exact Finset.eq_empty_iff_forall_not_mem.mpr fun j hj =>
      h ((mem_singleton.mp (hs hj)) ▸ hj)
  have hcomm : Commute (C u i) (B i) :=
    (Qubit.active_on _).supported.commute (B_on i) (by rw [ha]; simp)
  have he := hcomm.eq
  rw [CB] at he
  have hz : B i * C u i = 0 := by
    apply Matrix.ext
    intro a b
    exact (neg_eq_self ℂ ℂ).mp (congrArg (fun M : Joint ι => M a b) he)
  have hb : B i = 0 := by
    have hh := congrArg (fun A : Joint ι => A * C u i) hz
    simpa only [mul_assoc, C_square, mul_one, zero_mul] using hh
  have hn := B_square i
  rw [hb, zero_mul] at hn
  exact zero_ne_one hn

end Battery.Cycle
