import Battery.WitnessPauli
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Finite qubit supports

The basis consists of one bit per site and an arbitrary auxiliary index.
Locality is stated as an identity tensor factor in entries.  We prove
commutation from these entries, including when a charging matrix may
change the entire auxiliary register.
-/

noncomputable section

namespace Battery.Qubit

open Finset Matrix
open scoped Matrix.L2OpNorm

abbrev Bits (ι : Type) := ι → Bool
abbrev Basis (ι D : Type) := Bits ι × D
abbrev Op (ι D : Type) := Matrix (Basis ι D) (Basis ι D) ℂ
abbrev Native (ι : Type) := Matrix (Bits ι) (Bits ι) ℂ

variable {ι D : Type} [DecidableEq ι]

def cut (S : Finset ι) (x : Bits ι) : ↥S → Bool := fun q => x q.val

def agreeOff (S : Finset ι) (x y : Bits ι) : Prop := ∀ i, i ∉ S → x i = y i

variable [Fintype ι]

instance (S : Finset ι) (x y : Bits ι) : Decidable (agreeOff S x y) := by
  unfold agreeOff
  infer_instance

def ChargerOn (S : Finset ι) (A : Op ι D) : Prop :=
  ∃ m : Matrix ((↥S → Bool) × D) ((↥S → Bool) × D) ℂ, ∀ x y,
    A x y = if agreeOff S x.1 y.1 then m (cut S x.1, x.2) (cut S y.1, y.2) else 0

def BatteryOn [DecidableEq D] (S : Finset ι) (A : Op ι D) : Prop :=
  ∃ m : Matrix (↥S → Bool) (↥S → Bool) ℂ, ∀ x y,
    A x y = if agreeOff S x.1 y.1 ∧ x.2 = y.2 then m (cut S x.1) (cut S y.1) else 0

/-- Flip just bit i and preserve the auxiliary index. -/
def flip (i : ι) (x : Basis ι D) : Basis ι D :=
  (fun j => if j = i then !(x.1 j) else x.1 j, x.2)

def Inactive (i : ι) (A : Op ι D) : Prop :=
  (∀ x y : Basis ι D, x.1 i ≠ y.1 i → A x y = 0) ∧ ∀ x y, A (flip i x) (flip i y) = A x y

def Supported (S : Finset ι) (A : Op ι D) : Prop := ∀ i ∉ S, Inactive i A

section Bits
omit [Fintype ι]

@[simp] theorem flip_bit (i j : ι) (x : Basis ι D) :
    (flip i x).1 j = if j = i then !(x.1 j) else x.1 j := rfl

@[simp] theorem flip_aux (i : ι) (x : Basis ι D) : (flip i x).2 = x.2 := rfl

theorem flip_twice (i : ι) : Function.Involutive (flip i (D := D)) := by
  intro x
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j = i <;> simp [h]

theorem flip_pair (i j : ι) (x : Basis ι D) : flip i (flip j x) = flip j (flip i x) := by
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases hi : l = i <;> by_cases hj : l = j <;> simp [hi, hj]

theorem cut_flip {S : Finset ι} {i : ι} (hi : i ∉ S) (x : Basis ι D) :
    cut S (flip i x).1 = cut S x.1 := by
  funext j
  exact if_neg (show j.val ≠ i from fun e => hi (e ▸ j.property))

theorem agree_flip (i : ι) (S : Finset ι) (x y : Basis ι D) :
    agreeOff S (flip i x).1 (flip i y).1 ↔ agreeOff S x.1 y.1 := by
  unfold agreeOff
  apply forall_congr'
  intro j
  by_cases h : j = i <;> simp [h]

end Bits

theorem ChargerOn.supported {S : Finset ι} {A : Op ι D} (h : ChargerOn S A) :
    Supported S A := by
  obtain ⟨m, hm⟩ := h
  intro i hi
  constructor
  · intro x y hxy
    rw [hm, if_neg (fun hh => hxy (hh i hi))]
  · intro x y
    rw [hm, hm, cut_flip hi, cut_flip hi, agree_flip]
    rfl

theorem BatteryOn.charger [DecidableEq D] {S : Finset ι} {A : Op ι D}
    (h : BatteryOn S A) : ChargerOn S A := by
  obtain ⟨m, hm⟩ := h
  refine ⟨Matrix.of fun x y => if x.2 = y.2 then m x.1 y.1 else 0, ?_⟩
  intro x y
  rw [hm, Matrix.of_apply]
  by_cases hh : agreeOff S x.1 y.1 <;> simp [hh]

/-- Retain x off S and on the auxiliary, and take the S-bits of y. -/
def blend (S : Finset ι) (x y : Basis ι D) : Basis ι D :=
  (fun i => if i ∈ S then y.1 i else x.1 i, x.2)

section Blend
omit [Fintype ι]

theorem cut_blend (S : Finset ι) (x y : Basis ι D) :
    cut S (blend S x y).1 = cut S y.1 := by
  funext i
  exact if_pos i.property

theorem agree_blend (S : Finset ι) (x y : Basis ι D) :
    agreeOff S x.1 (blend S x y).1 := fun _ hi => (if_neg hi).symm

theorem agree_blend' (S : Finset ι) (x y : Basis ι D) :
    agreeOff S (blend S x y).1 x.1 := fun _ hi => if_neg hi

theorem blend_eq {S : Finset ι} {z x y : Basis ι D}
    (ho : agreeOff S x.1 z.1) (ha : x.2 = z.2) (hi : ∀ i ∈ S, z.1 i = y.1 i) :
    z = blend S x y := by
  refine Prod.ext (funext fun i => ?_) ha.symm
  by_cases h : i ∈ S
  · exact (hi i h).trans (if_pos h).symm
  · exact (ho i h).symm.trans (if_neg h).symm

theorem inactive_transfer {A : Op ι D} (S : Finset ι) (h : ∀ i ∈ S, Inactive i A)
    (x y : Basis ι D) : A (blend S x y) y = A x (blend S y x) := by
  induction S using Finset.induction_on generalizing y with
  | empty => simp [blend]
  | @insert i S hi ih =>
    have hs : ∀ j ∈ S, Inactive j A := fun j hj => h j (mem_insert_of_mem hj)
    by_cases he : x.1 i = y.1 i
    · have hl : blend (insert i S) x y = blend S x y := by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i <;> simp [blend, hj, hi, he]
      have hr : blend (insert i S) y x = blend S y x := by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i <;> simp [blend, hj, hi, he]
      rw [hl, hr, ih hs y]
    · have he' : (!(y.1 i)) = x.1 i := by
        revert he
        cases x.1 i <;> cases y.1 i <;> simp
      have hl : flip i (blend (insert i S) x y) = blend S x (flip i y) := by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i <;> simp [blend, hj, hi, he']
      have hr : blend (insert i S) y x = blend S (flip i y) x := by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i <;> simp [blend, hj, hi, he']
      rw [← (h i (mem_insert_self _ _)).2, hl, hr, ih hs (flip i y)]

end Blend

variable [DecidableEq D] [Fintype D]

/-- There is at most one contributing intermediate bit string in either
matrix product. Inactivity transfers the common S-bits of the other factor. -/
theorem BatteryOn.commute {S : Finset ι} {A C : Op ι D} (hA : BatteryOn S A)
    (hC : ∀ i ∈ S, Inactive i C) : Commute A C := by
  obtain ⟨m, hm⟩ := hA
  show A * C = C * A
  ext x y
  have hl : (A * C) x y = A x (blend S x y) * C (blend S x y) y := by
    rw [Matrix.mul_apply, sum_eq_single_of_mem (blend S x y) (mem_univ _)]
    intro z _ hz
    by_cases he : agreeOff S x.1 z.1 ∧ x.2 = z.2
    · by_cases hzy : C z y = 0
      · rw [hzy, mul_zero]
      exact (hz (blend_eq he.1 he.2 fun i hi => by
        by_contra hn
        exact hzy ((hC i hi).1 z y hn))).elim
    · rw [hm, if_neg he, zero_mul]
  have hr : (C * A) x y = C x (blend S y x) * A (blend S y x) y := by
    rw [Matrix.mul_apply, sum_eq_single_of_mem (blend S y x) (mem_univ _)]
    intro z _ hz
    by_cases he : agreeOff S z.1 y.1 ∧ z.2 = y.2
    · by_cases hxz : C x z = 0
      · rw [hxz, zero_mul]
      exact (hz (blend_eq (fun i hi => (he.1 i hi).symm) he.2.symm fun i hi => by
        by_contra hn
        exact hxz ((hC i hi).1 x z (Ne.symm hn)))).elim
    · rw [hm, if_neg he, mul_zero]
  rw [hl, hr, inactive_transfer S hC, hm, hm,
    if_pos ⟨agree_blend S x y, rfl⟩, if_pos ⟨agree_blend' S y x, rfl⟩,
    cut_blend, cut_blend, mul_comm]

theorem Supported.commute {S U : Finset ι} {A C : Op ι D} (hC : Supported U C)
    (hA : BatteryOn S A) (hd : Disjoint U S) : Commute C A :=
  (hA.commute (fun i hi => hC i (fun hu => disjoint_left.mp hd hu hi))).symm

end Battery.Qubit
